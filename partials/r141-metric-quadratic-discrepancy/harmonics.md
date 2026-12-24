# Selecting harmonics with small pair correlations

The [one-coefficient proof](onereal.md) and [two-coefficient proof](perturbation.md) give the following sharpened all-index lower bounds. For each fixed sequence $(c_n)$, almost surely in the indicated coefficient or coefficients, every sufficiently large $N$ satisfies
$$
 ND_N\gg
 \begin{cases}
 \sqrt N\big/(\log N\,(\log\log N)^{0.8835}) &
          x_n=c_n+\alpha n^2,\\
 \sqrt N\big/(\sqrt{\log N}\,(\log\log N)^{0.6666}) &
          x_n=c_n+\alpha n^2+\beta n.
 \end{cases}
$$
The [optimization supplement](harmonic-optimum.md) improves the two-coefficient exponent further to $0.6653$. We optimize only the choice of harmonics in the second-moment method. For comparison, the relevant extremal exponent in the second case is the one from [de la Bretèche, Munsch and Tenenbaum, *Small Gál sums and applications*](https://doi.org/10.1112/jlms.12378). We give an elementary common construction, including the different divisor weights in the first case.

## 1. The selection lemma

For $h,k$, write $g=(h,k), a=h/g,b=k/g$. Given $M=1$ or $2$, choose constants $0<c,z<1$ with
$$
 A=c(1-\log c),\quad \delta=1-A,\quad
 z^2+2Mz-1-A-2c\log z<0.                                             \tag{1}
$$
All logarithms are natural. We claim there is a set $\mathcal H$ of squarefree integers in $(H/2,H]$, for $H$ sufficiently large, such that with $L=\log H$ and $\omega$ counting distinct prime divisors,
$$
 |\mathcal H|\ge H L^{-\delta+o(1)},\qquad
 \sum_{h,k\in\mathcal H}\frac{M^{\omega(a)+\omega(b)}}{\sqrt{ab}}
       \ll H L^{-\delta+o(1)} .                                         \tag{2}
$$

Let $L_R=\log(2R)$, let $\omega(n;R)$ count prime divisors at most $R$, and require
$$
 |\omega(h;R)-c\log L_R|\le 3(\log L)^{2/3}
                   \quad(1\le R\le H).
$$
We take all such squarefree $h$ in the indicated interval. To see the lower bound, generate a random squarefree number $u$ from the primes $p\le H^{1/100}$, selecting each independently with probability $c/(p+c)$. Its law is proportional to $c^{\omega(u)}/u$, with normalizing sum $\asymp L^c$ by Mertens' estimate. The mean profile of the prime counts differs from $c\log L_R$ by $O(1)$ uniformly. The sum of the variances is $O(\log L)$, so Kolmogorov's maximal inequality gives simultaneous deviations at most $(\log L)^{2/3}$ with probability tending to one. Moreover $\mathbf E\log u\le(1/100+o(1))L$, so a fixed positive mass of these choices has $u\le H^{1/4}$. For these choices $\omega(u)=c\log L+o(\log L)$, so their reciprocal sum is at least $L^{A+o(1)}$. Multiply each by any prime in $(H/(2u),H/u]$. This keeps the required profile and gives distinct products by the unique large prime. The prime number theorem now gives the first assertion.

We use the elementary estimate for nonnegative multiplicative $f$ supported on squarefree integers with $f(p)\le 2$,
$$
 \sum_{n\le x} f(n)\ll\frac{x}{\log(2x)}
 \exp\left(\sum_{p\le x} f(p)/p\right).
$$
Indeed $\sum_{n\le x} f(n)\log n\ll x\sum_{d\le x} f(d)/d$ by factoring off one prime and using Chebyshev's estimate for the sum of log primes. Adding the corresponding bound for the weight $\log(x/n)\le x/n$ and using the Euler product proves it for $x\ge2$, and the rest is immediate.

Group the pairs by the dyadic range $R/2<\max(a,b)\le R$, including $R=1$ and allowing the last $R$ to be at most $2H$. Then $a,b\asymp R$, $g\asymp H/R$. Each member $h=ga$ has $c\log L_R+o(\log L)$ prime factors up to $R$, and $c\log(L/L_R)+o(\log L)$ larger ones, uniformly, also for the last range. Since all prime factors exceeding $R$ divide $g$, the summand in (2) is bounded by
$$
 \frac{L^{o(1)}}{R}
 L_R^{-2c\log z}(L/L_R)^{-c\log c}
 f_R(g)(Mz)^{\omega(a)+\omega(b)},
$$
where $f_R$ is multiplicative, supported on squarefree integers and has $f_R(p)=z^2$ for $p\le R$, $f_R(p)=c$ otherwise. Indeed the small-prime normalization counts the prime factors for both numbers, the large-prime normalization only once. The estimate just proved bounds each separate sum over squarefree $a,b\le R$ by $O(R L_R^{Mz-1})$.

For $R\le\sqrt H$, the sum of $f_R(g)$ over $g\asymp H/R$ is
$$
 \ll \frac{H}{R L}L_R^{z^2}(L/L_R)^c.
$$
Thus this dyadic contribution is
$$
 \ll H L^{-\delta+o(1)} L_R^{z^2+2Mz-2-A-2c\log z}.
$$
The exponent of $L_R$ is less than minus one by (1), so summing over these ranges is harmless.

For $R>\sqrt H$ we have $L_R\asymp L$ and the larger-prime normalization is bounded. Since $g\le2H/R< 2R$, there is at most one prime of $g$ above $R$ for large $R$, and $f_R(g)\ll (z^2)^{\omega(g)}$. Summing first over the dyadic ranges for each $g$ (only a bounded number since $g\asymp H/R$) gives the total bound
$$
 \ll H L^{2Mz-2-2c\log z+o(1)}
 \sum_{g\le H}\frac{\mu^2(g)(z^2)^{\omega(g)}}g
 \ll H L^{z^2+2Mz-2-2c\log z+o(1)}
 \ll H L^{-\delta+o(1)}
$$
by Mertens' estimate and (1). This proves (2).

## 2. Passing to discrepancy

Take $X=2^j$. On an interval of $Y\ge H$ consecutive indices inside $[1,X]$, the collision bounds in the two proofs give
$$
 \operatorname{Var} T_I(\mathcal H)
 \ll \frac{Y^2 j^{M-1}}{|\mathcal H|^2}
 \sum_{h,k\in\mathcal H}\frac{M^{\omega(a)+\omega(b)}}{\sqrt{ab}}
 \ll Y^2 j^{M-1}\frac{(\log H)^{\delta+o(1)}}H.
$$
Indeed take $M=1$ for two coefficients since $1/\max(a,b)\le1/\sqrt{ab}$. For one coefficient take $M=2$ since both reduced factors are squarefree, so $\tau(a)=2^{\omega(a)}$, and similarly for $b$. Choose
$$
 H=\lceil j^M(\log j)^{1+\delta+\epsilon}\rceil .
$$
The probability bound after dyadic chaining and the finite grid is summable for every fixed $\epsilon>0$, and the ignored suffix costs at most $2H=o(\sqrt X)$. As in the previous proofs, almost surely eventually $T_{[1,N]}(\mathcal H)\gg X$ simultaneously for $X/2\le N\le X$. Parseval then gives
$$
 (ND_N)^2\gg X|\mathcal H|/H^2\gg
 \frac{X}{j^M(\log j)^{1+2\delta+\epsilon+o(1)}}.
$$
For $M=1$ take $c=0.4815,z=0.3553$. For $M=2$ take $c=0.2647,z=1/8$. The left side of the strict inequality in (1) is respectively below $-0.00006$ and $-0.000046$, and $1/2+\delta$ is below $0.666597$ and $0.883472$ respectively. These numerical inequalities follow for example by expanding $\log x=2\sum_{r\ge0}((x-1)/(x+1))^{2r+1}/(2r+1)$ through $r=60$, bounding the remainder geometrically. Taking $\epsilon$ sufficiently small proves the stated exponents.
