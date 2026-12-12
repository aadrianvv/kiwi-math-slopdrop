# A spectral criterion for the continuous order of walk LIS

Let the increments be iid centered with finite positive variance. Write $\phi(t)=\mathbb E e^{itX}$. Suppose
$$
             |1-\phi(t)|\ge c |t|^{-\beta}\quad(|t|\ge t_0)
                    \quad\text{for some }0<\beta<2.               \tag{1}
$$
Then the expected longest increasing subsequence, for either strict or weak comparison, has order
$$
                           \sqrt n(\log n)^{3/4}.
$$
The normalized length and its reciprocal are tight. No density is required, even for convolution powers. The use of $|1-\phi|$ permits arithmetic distributions with a nontrivial shift, for which $|\phi|$ can equal one at arbitrarily large arguments.

## A Green estimate at reciprocal spatial resolution

By (1), $\phi(t)\ne1$ for every $t\ne0$, since exact equality persists on all integer multiples. Put $D(t)=|1-\phi(t)|$. For small enough fixed $a>0$, $D(t)\asymp t^2$ on $[-2a,2a]$. We claim
$$
                \int_{a\le |t|\le A r} D(t)^{-1}dt\ll_A r           \tag{2}
$$
for $r\ge1$ and every fixed $A$. In fact $D(t),D(s)\le\delta$ imply $D(t-s)\le4\delta$ by expanding $e^{i(t-s)X}$ as a product of one plus a difference in each factor and using $\mathbb E|e^{itX}-1|^2\le2\delta$. For small $\delta$ each such pair is therefore within $C\sqrt\delta$ or separated by at least $c'\delta^{-1/\beta}$, by compactness and (1). Also any such $t$ outside $(-a,a)$ has magnitude at least $c'\delta^{-1/\beta}$. In the domain of (2) a maximal $c'\delta^{-1/\beta}/2$-separated family therefore has size $O_A(r\delta^{1/\beta})$, even when the latter bound is small, and its $C\sqrt\delta$ neighborhoods cover the sublevel set. The part where $\delta/2<D\le\delta$ costs $O_A(r\delta^{1/\beta-1/2})$, proving (2) by dyadic summation.

For any interval of length $1/r$,
$$
        \sup_x \sum_{j=1}^{\lceil2r^2\rceil}
                 \Pr\{S_j\in[x-1/(2r),x+1/(2r)]\}\ll1 .            \tag{3}
$$
Majorize its indicator by $f(r(\cdot-x))$ with $f$ a fixed large multiple of $(\sin t/t)^2$. Fourier inversion and a geometric sum cost at most $C/r$ times the integral of $\min(r^2,D^{-1})$ over $|t|\le2r$, which suffices by (2) and the quadratic bound at zero.

For $0<\epsilon<1$ fixed and $N=\lfloor\epsilon^2r^2\rfloor$, we also have for all sufficiently large $r$,
$$
 \inf_{|x|\le 4\sqrt N}\sum_{j=N}^{2N}
       \Pr\{S_j\in[x-1/(2r),x+1/(2r)]\}\ge c_0\epsilon,            \tag{4}
$$
where $c_0>0$ is independent of $\epsilon$. Use a smooth nonnegative nonzero weight $w\le1$ supported inside $(1,2)$ on $j/N$, and minorize the indicator by $f(r(\cdot-x))$ where $f(t)=(1-4t^2)(\sin(At)/(At))^4$. Its transform is continuous and compactly supported, and its integral is positive for a large fixed $A$ by scaling. On $a\le |t|\le4Ar$ the weighted geometric sum is bounded by
$$
          C_m N(1+N D(t))^{-m}
$$
for any fixed positive integer $m$, by multiplying by $(1-\phi(t))^m$ and taking finite differences of the weights. This region contributes $o(1)$ to Fourier inversion since $ND(t)\gg_\epsilon r^{2-\beta}$ uniformly. On $|t|<a$ decrease $a$ if needed so $|\phi(t)|\le e^{-ct^2}$. With $t=u/\sqrt N$, dominated convergence and Riemann sums give the main term
$$
 \frac{\sqrt N}r\left[
 \left(\int f\right)\int_1^2 w(v)
 \frac{\exp(-x^2/(2N\sigma^2 v))}{\sqrt{2\pi\sigma^2 v}}\,dv+o(1)\right]
$$
uniformly in $x$, since the phase factor has modulus one and the transformed integrands converge in $L^1(du)$. Here $\sigma^2=\mathbb E X^2$. This proves (4).

## Upper bound

Use the time-block proof of [rotation.md](../walks/rotation.md) with $q=\lceil(\log n)^{3/4}\rceil$ and with the sharp occupation estimate of [upper.md](upper.md). In detail, by (3) the number $Y$ of visits to a single bin of width $1/q$ in the next $q^2$ steps has uniformly bounded conditional expectation from any starting position, including at a stopping time. Restarting at successive groups of a sufficiently large constant number of visits gives a geometric tail, hence $\mathbb E_t e^{4\lambda Y}\le C$ for fixed $\lambda>0$. By the maximal inequality its probability of being positive is at most $C(1+|S_t-z|/q)^{-2}$ for bin left endpoint $z$. Hölder on $(e^{\lambda Y}-1)\mathbf1_{Y>0}$ gives
$$
     \mathbb E_t e^{\lambda Y}\le
               \exp\{C(1+|S_t-z|/q)^{-3/2}\}.                     \tag{5}
$$
This replaces the bounded-increment estimate in [rotation.md](../walks/rotation.md).

Use times $1,\ldots,n$ by stationarity of increments. Take $H$ a dyadic integer comparable to $2\sup_{t\le n}|S_t|+\sqrt n+4$ and at least that large. Outside probability $O(n^{-3})$ one can restrict to $H=O(n^2)$ and integer origins (take $-H/2$) of absolute value $O(n^2)$ by the maximal inequality. For fixed $H$ and origin prescribe hit counts in the $Hq$ consecutive bins, aiming greedily at each unfinished bin in order, and split the runs further at the deterministic $q^2$ grid. Equation (5) holds on each such episode, since truncating can only decrease hits. For every fixed list the exponential of $\lambda$ times total hits minus the sum of the exponents on the right of (5) over episodes has expectation at most one by successive conditioning. Starts off the grid cost $O(Hq)$ since they follow bin completions.

Grid starts cost $O((H/q)(\log n)^{3/2})=O(Hq)$ simultaneously, outside probability $O(q^6 n^{-3})$, costing $o(1)$ in expectation. Indeed apply upper.md at length $\lfloor n/q^2\rfloor$ to $S_{jq^2}/q$ and charge any remaining last grid start $O(1)$. Its increment laws have variance $\sigma^2$ and first absolute moments bounded below uniformly by the central limit theorem and uniform integrability. This gives one choice of rescaling and uniform constants in upper.md, since the kernel lower bound follows from its value at zero and the Lipschitz bound, and all other law constants there use at most two moments. The dyadic width chosen in that proof for the rescaled walk is at most $C H/q$. At the grid starts the assigned left endpoints are monotone. To bound the weights in (5), one can first clip targets to the range of the rescaled grid walk, only increasing the weights. Floor these rescaled targets and sum common integer shifts with weights proportional to $(1+|j|)^{-3/2}$. The shifted singleton clock at the shift nearest to the error is bounded below, and the total weights are summable. The clipped schedule fits the width used in upper.md and every common shift remains admissible.

For $A Hq$ prescribed hits the number of schedules per interval is at most $(e(1+A))^{Hq}$. The above exponential estimate and the union bound therefore exclude completion for large fixed integer $A$, up to the stated exceptional probabilities and an exponentially small error. Any subsequence of this length realizes one of the tested schedules and implies its greedy completion. Since $\mathbb E H\ll\sqrt n$ this proves the upper bound.

## Lower bound

Delete zero increments if necessary. The conditioned nonzero law still satisfies (1), and the original walk contains a fixed positive fraction of its nonzero observations with high probability. Use the Brownian exit-pair embedding, crossing selection and bounded forbidden-launch budget of the [finite-variance argument](extensions.md), following [heavy.md](../walks/heavy.md) §3 with ties treated as in its §6. This part uses no density. Specifically, take $w$ a power of two within a factor two below $\eta\sqrt n/(\log n)^{3/4}$, $M=(\log w)^{3/2}$ and crossing size $r=C_1\sqrt M$. The constants may be chosen by first fixing $\epsilon$ below, then large $C_1$, then small $\eta$. The long-gap estimate is uniform over $r\ge1$. There are at most $4M$ selected steps per starting level, and the expected retained count is $\gtrsim M w$. Use disjoint ordered closed target intervals of length $1/r$ with positive separations inside $[\epsilon r,2\epsilon r]$ relative to each starting level. The room needed is at most $8M/r$.

Conditional on the skeleton signs, with probability bounded below a selected crossing either starts at an observation or has a pending pair with sides $\le\epsilon r/4$, by the same budget estimate. In the first case start fresh at once, and in the second wait until the pending pair ends. The path stays within $\epsilon r/2$ of the crossing start until then. As usual handle the prescribed upward sign by proving a joint lower bound with upward exit before conditioning on that sign. Later signs are independent of the history to the crossing endpoint.

From this fresh observation at displacement $z$ with $|z|\le\epsilon r/2$, count hits in the assigned interval at lags $N\le j\le2N$ as in (4). Their expected count before imposing the crossing restriction is at least $c_0\epsilon$. The expected number lost to prior exit is at most $C\epsilon^2$, as follows. A path reaching the crossing boundary before a hit has either moved at least $r/3$ from the fresh starting point in the first $N$ observation gaps or has moved at least $r/3$ from the hit position when read backwards in the final $N$ gaps. The two stretches cover the whole path since $j\le2N$. Each event has probability $O(N/r^2)$ by the stopped Brownian maximal inequality and the mean $\sigma^2$ per gap. For the reversed stretch use that its largest displacement from the end is at most twice its largest displacement from the beginning. For the first event condition on the first $N$ gaps and sum over the remaining $j-N$ increments using (3), adding one for lag zero. For the second event, for each $j$ the last $N$ translated gap paths have the same joint law and are independent of the preceding $j-N$ increments. Integrate against this common law after summing the hit probabilities for the preceding increments, again using (3). This proves the claimed loss without any density assumption.

Take $\epsilon$ small enough to leave expected count at least $c_0\epsilon/2$. Conditioning on the first such hit before exit, the expected subsequent count is bounded by (3). Thus the chance of a hit is bounded below, and at that hit upward exit has conditional probability at least $1/2$. Taking one per successful crossing gives a strictly increasing subsequence. The deterministic cap, time truncation and independent-block argument of extensions.md now apply unchanged, proving the lower bound and tightness.

## Examples

* For $X=\operatorname{Bernoulli}(p)-p$, (1) holds whenever $\|mp\|_{\mathbb R/\mathbb Z}\ge c m^{-\beta}$ for $m\ge1$ and some $\beta<2$. Indeed for $t=2\pi m+s$, $|s|\le\pi$, $1-|\phi(t)|\gg_p s^2$, while $|\phi(t)-e^{-2\pi i m p}|\le C s^2$ by centering. The triangle inequality gives the claim. This includes every $p$ of irrationality exponent strictly below three, hence almost every $p$ by Borel–Cantelli. Thus there is no iterated-logarithm loss even when the successive denominators grow as fast as $q_{j+1}\ll q_j^{2-\delta}$ for fixed $\delta>0$.
* Any compactly supported law with interval masses $\le C |I|^\kappa$ for $\kappa>1/2$ satisfies (1). We may decrease $\kappa$ to lie below one. For $|t|\ge1$, the event $\operatorname{dist}(tX,2\pi\mathbb Z)\le u$ has probability $O(|t|^{1-\kappa}u^\kappa)$ by covering the support with the corresponding $O(|t|)$ intervals. Take $u=c'|t|^{-(1-\kappa)/\kappa}$ small enough that the probability is at most $1/2$. Then $1-\operatorname{Re}\phi(t)\gg u^2$, as claimed.
* Every nondegenerate self-similar law on the line generated by finitely many strictly contracting similarities satisfies (1) after centering. In fact its characteristic function before centering satisfies $|\phi(t)|\le\sum_i p_i|\phi(c_i t)|$ for the contraction factors $0<c_i<1$. Choose $a>0$ small enough that $|\phi|$ is strictly below one on $a\min_i c_i\le|t|\le a$, by the positive variance, finite by compact support. Iterate until the first scaled frequency of magnitude at most $a$ on each branch. This gives a uniform gap for $|t|>a$, unchanged by centering.

For a concrete family outside the spread-out class take $Y=\sum_{j\ge1}\xi_j b^{-j}$ with independent fair bits and integer $b\ge3$, then center. Every convolution power is singular. Indeed for a sum $U$ of any fixed number $m$ of independent copies before centering, the averages of $e^{2\pi i b^k U}$ over $0\le k<N$ converge almost surely to $(\mathbb E e^{2\pi iY})^m\ne0$, by the ergodic theorem for the iid digit shift and $\prod_{j\ge1}\cos(\pi b^{-j})>0$. For Lebesgue almost every real input the corresponding average tends to zero by the ordinary base-$b$ digit shift. Translation preserves singularity. As $b$ increases the dimension of this family can be arbitrarily small.

## Scope and sources

This is an extension of the earlier [irrational rotation argument](../walks/rotation.md), which gave a logarithmic exponent under $\log q_{j+1}/\log q_j\to1$, and the occupation and long-gap estimates in this collection. The [oscillation examples](../../p5c-oscillating-exponents.md) rule out an assertion covering all irrational parameters. The polynomial characteristic gap here is a sufficient condition. We do not assert its necessity or a classification at the critical power two. In addition to the searches in [PRIOR.md](PRIOR.md), arXiv searches combining increasing subsequences with Bernoulli walks, Diophantine approximation, singular laws and Cantor walks did not locate an earlier matching result. The basic Fourier, concentration and ergodic arguments are classical.
