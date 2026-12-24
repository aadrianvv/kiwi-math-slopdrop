# Irrational two-point increments and the three-quarter exponent

Let $S_t=\sum_{i=1}^t(\xi_i-p)$ for iid Bernoulli variables of parameter $0<p<1$, with $p$ irrational. Suppose the successive continued fraction denominators of $p$ satisfy
$$
 \log q_{j+1}/\log q_j\longrightarrow1.
$$
This holds for Lebesgue-almost every $p$, since for each $\eta>0$ the sum of the measures of $\{\|kp\|<k^{-1-\eta}\}$ converges and $\|q_jp\|<1/q_{j+1}$.

**Proposed theorem.** For these parameters the length $L_n$ of a longest increasing subsequence of $S_0,\ldots,S_{n-1}$ satisfies
$$
 L_n=\sqrt n(\log n)^{3/4+o(1)}\quad\text{almost surely},\qquad
 \mathbf E L_n=\sqrt n(\log n)^{3/4+o(1)} .
$$
No ties are possible. Rational parameters have exponent $3/2$ for weak increase by the [lattice result](../../p5a-centered-walks.md). There are also [irrational parameters exhibiting oscillation](../../p5c-oscillating-exponents.md).

Put $L=\log n$, $l=\log L$, $M_0=(L/l)^{3/2}$ and let $q$ be the largest convergent denominator at most $\sqrt{M_0}$. Thus $q=L^{3/4+o(1)}$. In every block of $q$ consecutive integers $k$, the phases $\{-kp\}$ are within circular distance $1/q$ of a rotated grid of mesh $1/q$, in a bijective matching. Indeed replace $p$ by the convergent for the increments from the start of the block. Each interval of length $1/q$ therefore contains at most a constant number of phases, and each interval of length $5/q$ contains at least one.

## Upper bound by time blocks

Use fine bins $[i/q,(i+1)/q)$, $i$ integral. In any time block of $q^2$ increments started at an arbitrary stopping time, the count $Y$ of visits to a given bin at the next $q^2$ times has uniformly bounded conditional mean. Indeed the $k$th position from a fixed start has mass at most $C_p/\sqrt k$ at each possible value by the binomial mass bound. Only $O(1)$ indices in each group of $q$ consecutive indices can hit the bin by the phase property. Thus the mean is at most
$$
 C_p\left(1+\sum_{j=1}^{q-1}(jq)^{-1/2}\right)=O_{p}(1).
$$
Here and below constants with subscript $p$ may depend on the fixed parameter. The same estimate applies after every visit. Markov's inequality at successive stopping times of accumulating another fixed large number of visits gives a geometric tail. For some fixed $\lambda>0$, $\mathbf E_t e^{2\lambda Y}\le C_p$. If a bin has left endpoint $z$, the conditional probability of ever hitting it in this block is at most $C\exp(-c|S_t-z|^2/q^2)$ by the exponential maximal inequality for bounded independent centered increments. Hence by Cauchy–Schwarz
$$
 \mathbf E_t e^{\lambda Y}\le \exp\big(C\exp(-c|S_t-z|^2/q^2)\big). \tag{1}
$$
This holds also for any earlier truncation of the visits to that bin.

For convenience use times $1,\ldots,n$ by stationarity of increments. Let $H$ be the least dyadic integer above $2\max_{t\le n}|S_t|+\sqrt n+4$. For each possible value of $H$ and integer origin of absolute value at most $2n$, prescribe nonnegative hit counts in the $Hq$ consecutive bins of that width-$H$ interval. Use the greedy schedule of [the fine-bin proof](../../p5b-continuous-increments.md). It succeeds whenever a subsequence realizing the counts exists.

Break each run aimed at one bin additionally at the times $jq^2$, so an episode starting after time $t$ attempts hits at $t+1$ onward through the earlier of the next grid boundary, bin completion and the horizon. For each fixed schedule, conditioning successively in (1) shows that the exponential moment of
$$
 \lambda Z-C\sum_{\rm episodes}\exp(-c|S_t-z|^2/q^2)
$$
at parameter one is at most one, with $Z$ the total hits. Pad with empty episodes after completion. Episodes starting off the grid cost at most $Hq$ in the sum, since each follows a bin completion.

For grid starts the sum is bounded simultaneously, outside probability $O(n^{-2})$, by
$$
 C(H/q)L^{3/2}l^C. \tag{2}
$$
To verify this, use the [occupation proof](clock.md) on the walk $S_{jq^2}/q$ of length $\lceil n/q^2\rceil$. Its increments have fixed variance $p(1-p)$ and first absolute moments bounded below uniformly by the central limit theorem and uniform integrability. Consequently one fixed rescaling makes its kernel bounded below on $[-2,2]$, and all the constants in the clock proof are uniform. Indeed the kernel, its tail and its translate sum there use just the first two moments, as do the potential and variance bounds. The simultaneous estimates for $F_{H'}$ apply for every dyadic $H'$ between the square root of the new length and a fixed multiple of $n/q$, since the root estimate only requires this lower cutoff and all choices are polynomially bounded. Take $H'$ comparable to a sufficiently large constant times $H/q$. Floor the rescaled targets $z/q$, fill in omitted times monotonically and sum the kernel bounds for all common integer shifts with Gaussian weights. This dominates the left side in (2), since a shift bringing the target within one of the walk has weight at least a constant times the corresponding Gaussian term if the weight decay is chosen sufficiently slow.

For a prescribed total $A Hq$ with positive integer $A$, the number of schedules per interval is at most $(e(1+A))^{Hq}$. Take $A$ the ceiling of a sufficiently large constant times $1+L^{3/2}l^C/q^2$, with $C$ from (2) enlarged if needed. The probability of any completion on the event of (2) is at most a polynomial factor times $\exp(-c A\sqrt n q)$ by the preceding exponential moment and a union bound. The whole path fits in some such interval. As $\mathbf E H\ll\sqrt n$, this proves the required expectation upper bound, since $A=L^{o(1)}$. The stopping argument in [the overview](../../p5a-centered-walks.md) gives the almost sure upper bound.

## Lower bound by phase visits

Use [the continuous coupling](continuous.md), with the two barriers at $-p$ and $1-p$ for the observations. The observation gaps have mean $p(1-p)$ and the path between successive observations stays within one of the preceding observation. Choose crossing distance $r=C_0 M_0/q$ for a sufficiently large fixed $C_0$ and take $w$ the largest power of two below $\eta\sqrt n/r$ for small fixed $\eta$. Then the terminal parameter $M$ in §1 of that proof is comparable to $M_0$ with absolute bounds for all sufficiently large $n$. Use the selected up-steps through the first $\lceil Cw^2\rceil$ skeleton steps. At each level assign them disjoint ordered half-open bins of length $5/q$ in the band $[\epsilon r,2\epsilon r]$ relative to the starting height. There is room for all $\lceil2M\rceil$ bins by taking $C_0$ large after fixing small $\epsilon>0$.

Wait until the first observation strictly after a selected crossing starts. The intervening path stays within two of the starting height. From this observation, at distance at most two, count visits to the assigned bin before the crossing ends at observation lags
$$
 \epsilon^2r^2\le k\le 2\epsilon^2r^2 .
$$
There are $\gg_\epsilon r^2/q$ admissible lags by the phase property, since $r\ge q$. For each admissible lag the possible displacement is within $3\sqrt k$ of zero and has probability at least $c_p/\sqrt k$ by Stirling's formula. The probability of this displacement together with exit before the sample is $O_p((k/r^2)/\sqrt k)$. Indeed exit forces an observed displacement of magnitude at least $r/2$ at some time up to $k$. For the first half use the maximal inequality and the largest atom of the second half. For the other half reverse the order of the increments from the endpoint in the bin, which forces a reversed displacement of at least $r/4$, and use the largest atom of the first half. Thus taking $\epsilon$ sufficiently small leaves probability at least $c'_p/\sqrt k$.

The expected count is consequently $\gg_{p,\epsilon} r/q$. Starting anywhere, the expected number of hits in the next $\lceil2r^2\rceil$ observations without an exit restriction is $O_p(1+r/q)$ by grouping lags into blocks of $q$ as in the upper bound. Conditioning on the first hit therefore gives a fixed positive probability of success. At that hit upward exit still has conditional probability at least one half. As in §4 of the continuous coupling, later signs are independent of the history through that exit. This gives a uniform positive probability for each required hit conditionally on the skeleton signs, without any need for independence between hits.

The expected score is thus $\gtrsim Mw$, bounded deterministically by $2Mw$. The skeleton horizon has expected Brownian time $O(\eta^2 n)$, so choosing $\eta$ small and applying the law of large numbers for observation times gives length at least $cMw\gtrsim\sqrt n\,q$ with probability bounded below. Amplification on independent blocks as in [the overview](../../p5a-centered-walks.md) proves the lower bound almost surely and completes the proof.
