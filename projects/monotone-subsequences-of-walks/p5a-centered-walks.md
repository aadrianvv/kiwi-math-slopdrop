# The logarithmic powers for increasing subsequences in one-dimensional walks

**Research draft.** Let $S_0=0$ and take a real random walk with iid increments of mean zero and finite positive variance. Let $L_n$ denote the longest weakly increasing subsequence length of $S_0,\ldots,S_{n-1}$. A shift of the observation times by one gives the same distribution by stationary increments. All logarithms are natural.

We propose two different exponents in
$$
 L_n=\sqrt n\,(\log n)^{\theta+o(1)}\quad\text{almost surely},
 \qquad
 \mathbb E L_n=\sqrt n\,(\log n)^{\theta+o(1)}.
$$

| Increment law | Proposed $\theta$ | Upper argument | Lower argument |
|---|---:|---|---|
| Simple symmetric, or any finite support contained in a multiple of $\mathbb Z$ | $3/2$ | [Monotone occupation](supporting/walks/clock.md) | [Ordered forest](supporting/walks/forest.md) and the transfer below |
| Gaussian, Laplace, or any compactly supported law with bounded density | $3/4$ | [Fine bins](p5b-continuous-increments.md) using the occupation estimate | [Spreading the forest over levels and sampling](supporting/walks/continuous.md) |

Here the $o(1)$ in the exponent allows factors bounded above and below by fixed powers of $\log\log n$. The arguments do not give leading constants. The general upper bound with exponent $3/2$ requires only the stated first two moments. The upper bound with exponent $3/4$ holds whenever the density has summable unit-interval essential suprema.

[Angel, Balka and Peres](https://arxiv.org/abs/1407.2860) prove a lower bound of order $\sqrt n\log n$ for the simple walk. The first line improves this and sharpens the answer to their Question 5.1. [Mendonça (2016)](https://arxiv.org/abs/1610.02709) proposed a leading term $(1/e)\sqrt n\log n$ on the basis of simulations with continuous increments. The second line rules this out for all three finite-variance examples in his Table 2, including uniform increments. The proposed powers also differ from the single logarithm fitted in later simulations, including for the simple walk. See the [historical and search notes](supporting/walks/one-sources.md).

## Sharp orders in expectation and probability

The [upper bound](supporting/sharpwalk/upper.md), [lower bound](supporting/sharpwalk/lower.md) and [extensions](supporting/sharpwalk/extensions.md) give
$$
 \mathbb E L_n\asymp \sqrt n(\log n)^\theta
$$
for weak order on a lattice through zero with $\theta=3/2$, and for spread-out laws with $\theta=3/4$, under centering and finite positive variance alone. The ratio of $L_n$ to the displayed scale and its reciprocal are tight, by the independent-block argument below. No leading constant or almost sure constant-factor bounds are asserted. See [sources and scope](supporting/sharpwalk/PRIOR.md).

## Extensions and exceptions

* The [long-gap argument](supporting/walks/heavy.md) treats all laws supported in a multiple of $\mathbb Z$ under weak increase, with exponent $3/2$. For the continuous exponent it supplies a bounded-density lower bound. [Splitting off a density](supporting/walks/spread.md) gives exponent $3/4$ whenever some convolution power has a nonzero absolutely continuous component. These two extensions require only the two moments stated above and allow general subpowers of $\log n$ in the lower estimates.
* For centered Bernoulli increments with irrational parameter, [the phase argument](supporting/walks/rotation.md) gives $3/4$ for Lebesgue-almost every parameter. Yet [the oscillation argument](p5c-oscillating-exponents.md) gives the full interval $[0,3/2]$ of subsequential logarithmic exponents for a residual set of parameters, and also for a residual set of centered laws on $[-1,1]$. These examples have no ties.

## Extension to finite support on a lattice through zero

Rescale the support to integers with greatest common divisor one. It has both signs. A possible atom at zero can be dropped for a lower bound. Indeed deleting zero increments gives an independent sequence with the conditioned nonzero law, and with probability tending to one a fixed positive fraction of the increments are nonzero. Any increasing subsequence in the corresponding shorter walk lifts to one of the original walk. We can therefore assume there is no atom at zero.

Use the Brownian coupling of [the continuous lower argument, §2](supporting/walks/continuous.md), with the same two-sided exit sampling and the atomic measures $\mu_\pm$. Keep integer units, so the mean time per observation is the positive variance of the increment, denoted by $\sigma^2$. If the steps have absolute value at most $b$, the path between consecutive observations stays within $b$ of the earlier observed position. All observed positions are integers. The skeleton at successive moves of a fixed integer distance $r$ is a simple symmetric walk in units of $r$.

On each selected upward skeleton crossing from $jr$ aim for the **same** observed point $jr$ every time this level occurs. At the first observation strictly after the crossing starts, the displacement from $jr$ is an integer $z$ with $|z|\le2b$. The path has stayed within $2b$ of $jr$ so far. For each of these finitely many $z$ there is a fixed word of allowed increments summing to $-z$. Indeed Bézout gives integer coefficients and there is a zero-sum relation with all coefficients positive, obtained by pairing steps of opposite signs so that each step is used. Add multiples of this relation to achieve nonnegative coefficients. Choose $r$ larger than $3b$ and than every absolute partial position in those words started at $z$ plus $2b$.

Following the corresponding word now has uniformly positive conditional probability. During it the path cannot exit the crossing interval. At the resulting observation at $jr$ it still has probability $1/2$ of exiting upwards. Thus each selected up-step has a uniformly positive conditional chance to supply its target even when we condition on all the skeleton signs, by the same sign-suffix argument as in [§4](supporting/walks/continuous.md). No spacing of target observations within a level is needed for weak order.

Use the original terminal allocations from the [forest proof](supporting/walks/forest.md) with $w$ the largest power of two below $\eta\sqrt n$ and $N=\lceil Cw^2\rceil$ skeleton steps. Discard if the required excursions do not finish in these $N$ steps. With $C$ large and fixed this gives expected selected count $\gtrsim w(\log w/\log\log w)^{3/2}$ and a deterministic cap at a constant multiple of this quantity. By the preceding paragraph the same statements hold for successful observations. The expected time of the skeleton horizon is $Nr^2$ and the $(n-1)$st observation time exceeds $\sigma^2 n/2$ with probability tending to one. Choose $\eta$ sufficiently small and use Markov's inequality and the cap to discard late output at a cost of at most half the expected score. This proves the matching positive-probability lower bound.

## From positive probability and means to almost sure bounds

In either line of the table, with a fixed positive probability the optimum is at least $c\sqrt n(\log n)^\theta/(\log\log n)^C$. At $n=2^m$, divide the observations into $\lceil(\log m)^2\rceil$ disjoint consecutive blocks of equal length up to rounding. Their internal counts are independent and the full count dominates every one. The probability all fail the lower bound for their size is summable in $m$. Reducing the length in this way costs at most a fixed power of $\log m$.

For the upper bound put $u=\lceil2\mathbb E L_n\rceil$. Stop at the first prefix reaching $u$. Its probability of occurring by the horizon is at most $1/2$. Subsequences split at this index into two parts, and by independence after stopping the remaining count is stochastically bounded by a fresh copy. Hence $\Pr(L_n\ge ju)\le2^{-j}$ by induction. Taking $j=\lceil4\log m\rceil$ is enough for summability. Borel–Cantelli and monotonicity between dyadic sizes prove the assertions.

## Partial Lean verification

The [transfer theorem](../../formalization/KiwiLean/P5a/Transfer.lean)
works for any iid real increments. Write $M_n=\mathbb E L_n$. Almost surely,
for all sufficiently large $n$,
$$
 M_n\le400(\log\log n)L_n,\qquad L_n\le400(\log\log n)M_n.
$$
Consequently, whenever $\log(M_n/\sqrt n)/\log\log n$ has a limit, so does
the corresponding sample statistic, with the same limit.

For a short proof of tightness relative to $M_n$, let $p(u)=\Pr(L_n\ge u)$.
[Stopping at the first prefix](../../formalization/KiwiLean/P5a/Blocks.lean)
with $u$ selected observations gives $p(u+v)\le p(u)p(v)$ for positive
integers $u,v$. Summing over $v$ yields $M_n\le u+p(u)M_n$. Thus
$\Pr(L_n<u)M_n\le u$. With Markov's inequality this bounds the tails
of both ratios. The [finite-sample bounds](../../formalization/KiwiLean/P5a/Scale.lean)
use disjoint blocks and subadditivity of $M_n$ to make both tails geometric
before applying Borel–Cantelli.

The [replay](../../formalization/replays/check-p5a.sh) also checks
[predictable clock comparisons](../../formalization/KiwiLean/P5a/BernsteinClock.lean)
and [independent tree band estimates](../../formalization/KiwiLean/P5a/OffspringBand.lean).
The [simple symmetric lower bound](../../formalization/KiwiLean/P5a/SimpleLower.lean)
now gives $\mathbb E L_n\ge c\sqrt n(\log n)^{3/2}$ for all sufficiently large $n$.
For all centered iid increments with finite positive variance, Lean also
proves an [upper bound](../../formalization/KiwiLean/P5a/LogCube.lean)
of $C\sqrt n(\log n)^3$. At a squared dyadic horizon the
[maximum displacement estimate](../../formalization/KiwiLean/P5a/WalkMaximum.lean)
puts the path inside a fixed centered interval with probability at least
$7/8$. Intersecting with the clock comparison event and the lower-tail
estimate relative to the mean gives the bound without integrating over
random root intervals. See also the
[sample-path consequences](../../formalization/KiwiLean/P5a/PathBounds.lean).

For a density with summable unit-interval essential suprema, the
[Lean fine-bin argument](../../formalization/KiwiLean/P5a/FinePower.lean)
halves the log power in the occupation bound. In particular it proves
$\mathbb E L_n\le C\sqrt n(\log n)^{3/2}$ unconditionally in this class.
A single fixed interval still suffices. Pad the interval by one dyadic
level and [clamp](../../formalization/KiwiLean/P5a/FineClamp.lean)
every translated schedule to it. On the localization event this only
increases the clock score, since $K$ decreases away from zero on each
half-line. This controls the total conditional hit probability for each
[ordered word of fine bins](../../formalization/KiwiLean/P5a/FineUnion.lean).

To reach the sharper upper power $3/2$, the
[remaining estimates](../../formalization/KiwiLean/P5a/FineMean.lean)
concern the fine levels, starting at $\lceil(\log n)^{1/4}\rceil$.
The [coarse bound](../../formalization/KiwiLean/P5a/FineLevels.lean)
allows this later start by absorbing a quadratic term. Lean proves
the [dense comparison](../../formalization/KiwiLean/P5a/DenseComparison.lean)
for coded spatial choices and ordered intervals chosen after observing
the path. This gives the [moving-target variance estimate](../../formalization/KiwiLean/P5a/MovingGrouped.lean)
on each fixed spatial grid. Completing the fine-level estimates would also give the upper
power $3/4$ under the density hypothesis. The extensions of
the lower bound to general lattice and spread-out increments and the
spread-out upper bound also remain open in Lean.

For the [nested queries](supporting/sharpwalk/lower.md), the
[Lean construction](../../formalization/KiwiLean/P5a/QueryCount.lean)
uses a fixed number of rows and ranks per cell at each scale. The starting
rank moves with the profile, so the answers still determine where to look
next. [Disjointness](../../formalization/KiwiLean/P5a/BandPlan.lean)
along the realized sequence of queries suffices. Changing only the values
in the next band cannot affect earlier answers. Summing over the possible
transcripts shows that the next band has its original independent law.

The [gain estimate](../../formalization/KiwiLean/P5a/Grid.lean) uses the
same array for querying and for the stopped recursion of the active counts.
With $w=ka$ and $h$ rounds, the expected sum of positive query answers on
the event that **all** profiles pass the count test is at least
$h\sqrt{wm\delta}/192$ when the explicit failure bound is at most $1/2048$.
This common event is used only to bound the contribution of the queries.
The actual split uses the count test on the chosen profile. For every
unqueried rank, changing that rank's own tree leaves its reservation
decision unchanged. Its centered contribution therefore has mean zero
before imposing the test. The [loss on failure](../../formalization/KiwiLean/P5a/Loss.lean)
is controlled by the second moment of the sum over the entire grid.
The [allocated trees](../../formalization/KiwiLean/P5a/AllocatedFresh.lean)
retain their independent law given their starting rank and number on success.

The [forest proof](../../formalization/KiwiLean/P5a/ForestSplit.lean)
caps the score at a fixed multiple of the width, with the same multiple
at all depths of the iteration. For the passage to a walk, give each
tree an excursion sign and compare the path with its reflection. Every
selected vertex belongs to a positive excursion in one of the two paths.
The [signed contours](../../formalization/KiwiLean/P5a/SignAverage.lean)
give disjoint prefix events for forests with the same number of roots.
Summing their probabilities recovers the forest law on completed trees.
A [cutoff estimate](../../formalization/KiwiLean/P5a/ForestCutoff.lean)
controls both the chance of reaching the depth cutoff and the chance
of exceeding the walk horizon before then.
