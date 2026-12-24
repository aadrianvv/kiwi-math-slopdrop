# A finite Gaussian chain with strict gaps

**Lemma.** Let $d\ge2$ be fixed, $N=2^m$, and let $B$ be standard Brownian motion in $\mathbb R^d$ on $[0,N]$. As in the [exponent note](exponent.md), $a_m$ is the expected maximal number of unit cells $[j,j+1]$ in which one may choose a witness each in order, giving a coordinatewise nondecreasing chain. For all sufficiently large $m$, with probability bounded below by an absolute positive constant, the integer samples $B(0),\ldots,B(N-1)$ have a chain of length at least
$$
 c_d a_m/m^{12}
$$
whose consecutive values increase by at least $m^2/2$ in **each** coordinate.

## Thinning and shearing

With probability $1-O_d(N^{-3})$, all the following hold.

1. On every unit cell the displacement from its start has sup norm at most $C_d\sqrt m$.
2. All sample positions have sup norm at most $N$.
3. Every square of side $m^5$ in the regular grid of the first two spatial coordinates contains at most $C m^{12}$ projected sample positions counted with multiplicity.

The first two bounds follow from the reflection principle and Gaussian tails. For the third, at most $O(N^2)$ squares meet the bounding box in item 2. For each fixed square, starting at an arbitrary point, the expected visit count in $N$ samples is at most
$$
 1+\sum_{j=1}^{N-1}\min(1,m^{10}/(2\pi j))\le C_0 m^{11}
$$
by the planar Gaussian density. Hence the probability of at least $k\lceil2C_0m^{11}\rceil$ visits is at most $2^{-k}$ by stopping after successive groups of $\lceil2C_0m^{11}\rceil$ visits and using the Markov property. A union bound with $k=8m$ suffices.

On this event take a maximizing chain of witnesses and retain the first one, then the first subsequent one at sup distance at least $m^5$ from the last retained one, continuing greedily. Each retained point accounts for at most $C' m^{12}$ witnesses including itself. Indeed, their corresponding distinct integer cell starts project into a square of side at most $3m^5$ by item 1, which meets at most a constant number of grid squares from item 3.

Let $T_s=I+s\mathbf1\mathbf1^\top$ for $0\le s\le m^{-3}$. For $s=m^{-3}$, each retained difference has nonnegative coordinates and one at least $m^5$, so after applying $T_s$ all its coordinates are at least $m^2$. Replacing each retained point by the sample at the beginning of its cell costs only $O_d(\sqrt m)$ in each difference. Write $F$ for the maximal length on integer samples with coordinate gaps at least $m^2/2$. In particular
$$
 \mathbb E F(T_{m^{-3}}B)\ge c_d a_m/m^{12},
$$
using the bound $N$ on the original witness count on the exceptional event and $a_m\ge1$.

## Removing the shear

Put $f(s)=\mathbb E F(T_s B)$. We show $|f'(s)|\le C_d m^2 f(s)$ throughout the indicated range. Regard the sampled path as cumulative sums of $N$ increments (including an unused last increment). Apply the orthogonal Haar transform in the time variable to these increments. Under the law of $T_s B$ the resulting vectors $Z_\nu$ are independent centered Gaussians of covariance $T_s^2$. The transform consists of the normalized constant vector and one normalized wavelet on each nonsingleton dyadic block of increments, constant with opposite signs on its two halves and zero elsewhere.

For each coefficient let $D_\nu$ be the derivative in $s$ of the log density of $Z_\nu$. With $e=\mathbf1/\sqrt d$,
$$
 D_\nu=\frac d{1+ds}\left(\frac{\langle Z_\nu,e\rangle^2}{(1+ds)^2}-1\right).
$$
It is centered and has a uniform exponential tail for fixed $d$. Differentiation of this finite product density under the integral, valid by Gaussian domination since $F\le N$, gives
$$
 f'(s)=\sum_\nu \mathbb E_s[F D_\nu].
$$
For a wavelet on the increments from time $l$ through time $r$ (that is, increments numbered $l+1,\ldots,r$), changing the coefficient affects sample positions only at indices $l<j<r$, by zero sum. Let $F_\nu$ be the optimum avoiding those interior indices. For the constant coefficient set $F_\nu=0$. In each case $F_\nu$ is independent of $Z_\nu$, so we may replace $F$ by $F-F_\nu$ in this summand. For one common maximizing chain, $0\le F-F_\nu$ is at most the number of its deleted indices, since deleting entries preserves the gap condition. Thus in each of the $m$ wavelet levels,
$$
 \sum_{\nu\text{ in level}}(F-F_\nu)\le F
$$
pointwise by disjointness. The constant coefficient costs one further level.

Consequently $|f'(s)|\le(m+1)\mathbb E_s[F\max_\nu |D_\nu|]$. The maximum has tail at most $C_d N e^{-c_d t}$ at $t>0$. Splitting at a sufficiently large $C'_d m$, using $F\le N$ above that point and $f(s)\ge1$, gives the asserted derivative estimate. Integration to $m^{-3}$ loses a factor of at most $\exp(C_d/m)$. Hence $f(0)\ge c'_d a_m/m^{12}$.

Finally $F$ has the same geometric upper tail in units of its mean as the weak chain count. Stop at the first prefix reaching $u=\lceil2 f(0)\rceil$, which occurs by the horizon with probability at most one half. The remaining count is bounded stochastically by a fresh copy since the criterion is translation invariant and increments are independent. Subadditivity gives $\Pr(F\ge ku)\le2^{-k}$. Thus $\mathbb E F^2\le C f(0)^2$, and the lemma follows by Paley–Zygmund.
