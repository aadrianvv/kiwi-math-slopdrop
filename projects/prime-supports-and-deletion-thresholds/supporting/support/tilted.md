# The supercritical range within one logarithmic factor

Continue the [prime-support notation](../../p16a-prime-supports.md). Write $L=\log n$, $J=\log L$, $U=\log(n/t)$ and
$$
 d=\max_{r\in\mathbb Z,\ r\ge3}\frac{U-J-L/r}{r-2}.
$$
Suppose $U=o(L)$ and
$$
 d\ge \tfrac12(J+\log J).
$$
Then with absolute constants,
$$
 \boxed{\quad e^d/d\ll f(\pi(n)+t,n)\ll e^d.\quad}
 \tag{1}
$$
In particular for $U\sim c\sqrt{LJ}$ with fixed $c>\sqrt2$, the bounds are $e^{U^2/(4L)}/J$ and $e^{U^2/(4L)}$ up to constant factors. The exact $U$ is used in the exponent. The shift by $J$ in $d$ matters further from the transition.

Put $h=L/U$. Then $h\to\infty$ and
$$
 d\sim U^2/(4L),\qquad h^2d\sim L/4.
$$
Indeed a positive numerator requires $r>h$, hence $d\le (1+O(1/h))U^2/(4L)$ by maximizing $U/r-L/r^2$. Thus $J=o(U)$ and rounding $2h$ gives the matching lower bound. Every maximizer satisfies $r\sim2h$, by the unique maximum of $1/x-1/x^2$ for $x\ge1$. When $d=O(J)$ the rounding, the shift $J$ and the denominator correction all cost $O(J/h)=o(1)$ in $d$.

## Lower bound

Use the construction of [the alteration proof](alteration.md) with $r$ a maximizing integer, $\mu=L/r$ and index range $[-r,r]$. As there, the pool prime count $N$ and the number $D$ of admissible squarefree products satisfy
$$
 N\ll e^{\mu+r}/\mu,\qquad
 D\ge \frac n{r!}\left(\frac{c_0}d\right)^r
$$
since $\mu/r\sim d$. In particular $N=o(t)$ and $D/t\to\infty$, since $r\log(rd)\le(1/2+o(1))U$. Indeed $U/r\sim 2d$, $\log(rd)=J/2+(\log d)/2+O(1)$ and $d\ge J/2$. Select $m=N+t$ distinct products uniformly without replacement. For $r\le s\le c e^d/d$, the expected number of $s$-subsets supporting at least $s+1$ products is bounded by
$$
 \binom Ns\binom m{s+1}
 \left(\frac{s^r}{r!D}\right)^{s+1}
 \le\left(\frac{e^2Nm s^{r-2}}{r!D}\right)^{s+1}.
$$
Here $s\le N$. The logarithm of the base is at most
$$
 \mu-U-\log\mu+(r-2)d+2\log d+(r-2)\log c+O(r)
 =\log\frac{d^2}{L\mu}+(r-2)\log c+O(r).
$$
The first term is negative for large $n$. Choose $c$ small and sum the resulting geometric bound, which tends to zero as $r\to\infty$. Add the singleton primes outside the pool.

## Upper bound and graph extraction

Set $w=d+1$, $B=e^w/w$, $R=\lceil C e^w\rceil$ with a sufficiently large absolute $C$. We have $B\ge c_0 h$ for an absolute $c_0>0$ by the lower cutoff on $d$. From a given family discard the $o(t)$ members having more than $10U/J$ distinct prime factors by the divisor bound (6) in [the alteration proof](alteration.md). Indeed $\log(U/J^2)\ge(1/2-o(1))J$. Also discard as there the $o(t)$ members with log radical below $L-6U$. If fewer than $t/4$ remaining integers have largest prime factor at most $n^{3/4}$, use the same repeated-pair argument as there. This is possible since $U/J=o(e^w)$ and $R=n^{o(1)}$. Hence we may use $\gg t$ remaining integers with every prime factor at most $n^{3/4}$.

We explain the graph target. We reserve $O(B)$ primes. Each graph edge represents one integer whose other prime factors are its two endpoints, allowing dummy vertices. Alternatively each edge represents two integers with the same first prime and with the two second primes as endpoints, all other primes reserved. Each integer is used only once. Suppose the graph has $v$ vertices, $\log(2v)=O(U)$, and $E$ edges with
$$
 E/R\to\infty,\qquad E/v\ge \exp(c_1 h)
 \tag{2}
$$
for some absolute $c_1>0$. By the entropy proof of [the bicycle bound](../../p16a-prime-supports.md), even after deleting half the edges there is a bicycle with $O(1+\log(2v)/h)=O(d)$ edges. Indeed one needs a length $\ell$ with $(2E/v-1)^\ell>3v$ using the current edge count. Extract edge-disjoint bicycles successively until the number of represented integers first exceeds $R$. Each pays at least one unit of excess over its vertices, also upon lifting a paired edge at a cost of at most one extra prime. The accumulated excess is $\gg R/d$ and the overshoot is $O(d)=o(B)$. Choosing $C$ large pays for all reserved primes as well as the overshoot. Pad to exactly $R$ primes.

### The case $d\le2J$

Here $U\asymp\sqrt{LJ}$ and $10U/J=O(h)$. If $\gg t$ usable integers have largest prime $p>e^{10U}$, take $P'=p$ and let $Q'$ be the product of the next $1000$ largest distinct primes, or all remaining ones if fewer. The remaining log radical after $P'$ is at least $L/5$, so $\log Q'\ge 2U$ by averaging ($U^2/L\le(8+o(1))J$). As in [the rectangle argument](alteration.md) group by dyadic ranges $[P,2P)$ and $[Q,2Q)$, then pigeonhole the cofactor. This gives density $\rho\ge e^{-U-O(J)}$ in a simple bipartite graph. Two vertices on the $Q$ side have at least $P(\rho/2)^2\gg R$ common neighbours since $\rho Q\gg1$. Taking $\lceil(R+1)/2\rceil$ neighbours gives the required support, since $2000+10U/J=o(R)$.

Thus we can take $\gg t$ integers with largest prime at most $e^{10U}$. Let $a\ge b$ be the logs of the two largest distinct prime factors, rounded up to integers. Fix both values on $m\gg t/L^2$ members. Here $b\gg U$ since their log radicals are at least $L-6U$ and they have $O(h)$ factors. Reserve independently each prime $p\le e^b$ with probability $p^{-1+w/b}$. The expected number reserved is $O(B)$ by the unit-interval sum used for (5) in [the alteration proof](alteration.md), since $b=O(L)$ and $e^{w/2}J=O(B)$.

Keep an integer if all its distinct primes after the first two have been reserved. Its probability is at least $\exp(-(1-w/b)(L-a-b+2))$. Conditional on this event, only $O(h)=O(B)$ primes are forced, so by Markov's inequality at least half the conditional mass has reserve size $O(B)$ with a uniform constant. Thus some such reserve gives a graph with
$$
 \log E\ge a+b-U+(L-a-b)w/b-O(J)
 \ge a+2\sqrt{Lw}-U-O(J)\ge a+c_2h
$$
for an absolute $c_2>0$. The last step uses $d=U^2/(4L)+o(1)$. There are at most $2e^a$ vertices, and $a\gg U$, giving the graph target.

### The case $d>2J$

Initially reserve all primes up to $e^w$, costing $O(B)$. Group by the number $r$ of distinct prime factors above $e^w$, and the logs $a\ge b$ of the largest two of these rounded up. If $\gg t$ integers have at most two such factors, use the ordinary graph on these primes, with dummies for missing endpoints. It has $E\gg t$, $v\le 2+n^{3/4}$, so despite $\log v$ possibly exceeding $O(U)$ it has bounded bicycle length by the same entropy argument. This suffices.

Consider therefore $\gg t$ integers with $r\ge3$. For each let $x_1\ge\cdots\ge x_r>w$ be the actual logs and $\sigma=\sum x_i$, $z=(x_1+x_2)/2$. Define
$$
 G=L/r+(r-2)d-(U-J),\quad
 \Delta=(L-\sigma)(1-1/r)+z-\sigma/r .
$$
Both are nonnegative. Put $\lambda=\min\{1/(2r),w/(2b)\}$, $\beta=w-\lambda b$. For primes $e^w<p\le e^b$ reserve independently with probability $e^\beta p^{-1+\lambda}$. The log probability of retaining all factors after the two largest is
$$
 -(\sigma-2z)+(r-2)w-\lambda\big((r-2)b-(\sigma-2z)\big).
$$
The last loss is at most $\Delta/2+1$ since $b\le z+1$ and $\lambda r\le1/2$. Consequently the log expected number of retained integers, for $m$ integers in this group, is at least
$$
 \frac{a+b}{2}+\log(m/t)-J+
 G+\tfrac12\Delta+r-O(1),
 \tag{3}
$$
using the minimum $\Delta$ in the group. In fact (3) bounds the log of $m$ times a common lower bound for each probability.

We specify the group choice carefully. Call a group central when
$$
 h/2\le r\le 16h,\qquad U/100\le b\le a\le10U .
$$
Outside these groups $G+\Delta/2\gg U+a$. To see this, for $r<h/2$ use $L/r>2U$, and for $r>16h$ use $(r-2)d\ge(4-o(1))U$. When $a>10U$ the identity
$G+\Delta=L-\sigma+z+(r-2)d-(U-J)$ gives the stronger margin in $a$. If $r\le16h$, $a\le10U$ and $b<U/100$, then $\sigma\le a+rb<L/2$ for large $n$.

If a positive proportion is outside, take a group with $m\gg t/L^3$ there. Replace the reserve probabilities for $e^w<p\le e^b$ by $e^{w-3\log d}/p$ throughout this noncentral case. Mertens' estimate gives mean $O(e^w J/d^3)=O(B)$. Since the original probabilities were at most $e^w/p$, the loss in (3) is at most $3r\log d=o(G+\Delta/2)$ because $G\gg rd$ when $r>16h$, and otherwise $r=O(h)$. Hence the remaining margin over $(a+b)/2$ is $\gg U+a$.

If a positive proportion is central, the tilted probabilities have mean $O(B)$, since $\lambda b\gg d$ and the same unit-interval estimate gives
$$
 O\left(e^\beta \left(e^{\lambda b/2}J+e^{\lambda b}/(\lambda b)\right)\right)=O(B).
$$
Choose a central group with $m\ge t L^{-4}$ and $\log(m/t)\ge-\Delta/4-O(\log h)$. Indeed at fixed $r$, both $|a-L/r|$ and $|b-L/r|$ are $O(1+\Delta)$. This follows from
$z-\sigma/r\ge (r-2)(x_1-x_2)/(2r)$ and $L-\sigma\le 2\Delta$.
Thus summing $\exp(-\Delta/4)$ over the possible pairs costs $O(1)$ per $r$, and the two lower thresholds on $m$ can be imposed simultaneously by summing them over all groups. By (3) we have in this case
$$
 \log (m p_0)\ge (a+b)/2-J+c_3h
$$
with $p_0$ a common lower bound for the probabilities. Since $\log a,\log b=J-O(\log h)$ for central groups, this exceeds $\log\sqrt{V_1 V_2}$ by $\gg h$, where $V_1=e^a/a$, $V_2=e^b/b$.

In both cases thin further by independent coins to the common probability $p_0$, and pair retained integers disjointly at their first prime, making graph edges on the second primes. As in [the main proof](../../p16a-prime-supports.md), Harris's inequality gives expected pair count
$$
 \gg m p_0\min(1,m p_0/V_1).
$$
Here $m\gg V_1$ and there are $O(V_i)$ primes in the respective positions. Since $B\gg L^{3/2}$ when $d>2J$, Chernoff permits restricting to reserve size $O(B)$ at expected loss $o(1)$, even bounding counts trivially by $n$. The central case therefore gives $E\ge V_2\exp(\Omega(h))$, with $\log V_2\gg U$. In the other case $E\ge V_2\exp(\Omega(U+a))$. These estimates ensure $E/R\to\infty$. They give the graph target directly in the central case, and bounded bicycle length in the other case since $\log(2v)\le a+O(1)$. This proves (1).
