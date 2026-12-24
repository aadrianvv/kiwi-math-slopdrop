# The transition above the square

Take the notation of [the leading constants](precise.md), in particular $y=J^{100}$ and $\eta=J^{-30}$. Uniformly for $x=z^{2+\delta}$ with $0\le\delta=o(1)$,
$$
 \frac{L H_{11}(x,y,z)}x
 \sim C_2 J + \frac{J^2}2\,\delta\log(1/\delta),
$$
using zero at $\delta=0$. In particular if $\delta J\log J\to\lambda$ with $0\le\lambda<\infty$, then $L H_{11}/(xJ)\to C_2+\lambda/2$.

Use the same full-block reduction, including the discarded band, which holds throughout $z^2\le x\le z^4$. Thus $j\le2$, and the $j=0$ terms are negligible.

## One small prime

For $j=1,h=1$ we count $n=apc$ as at the square with $\tau(a)+\kappa=11$ and $p$ small. The choices of prime $c>z$ contribute $(C_2+o(1))xJ/L$ unchanged since $ap=z^{o(1)}$. If $c$ has two prime factors, the smaller is in $(z,z^{1+\delta/2}]$ and has reciprocal mass $O(\delta+1/L)$. Counting the larger prime last shows these cases are negligible since $S(y)$ is bounded. Three factors are impossible, and $c=1$ gives $n\le x/L^2$.

If $j=1,h>1$, there is a divisor $d\mid b_1$ with $z<d\le z^{1+\delta}$. Indeed if $c>1$ then $b_1\le z^{1+\delta}$ and $b_1>z$ by the complete-block obstruction. If $c=1$ then $z^{2-2\eta}<b_1\le z^{2+\delta}$, so complementary divisors cannot both be at most $z$ by the discarded band. If every pair split at $z$, then $h$ would be a power of two at least four, impossible as in the square calculation. Thus some pair has both members above $z$, proving the claim.

Apply the same band estimate to d. It and its complement each have a prime above $z^{1/20}$ by size. Keeping one such prime in d for the reciprocal sum gains the factor $O(\delta+1/L)$, and counting the complementary prime last gives the bound
$$
 O\left(\frac xL J(\log J)^{12}(\delta+1/L)\right).
$$
Here only one prime is small and the other reciprocal prime sums cost $O(\log J)$ each. This is negligible relative to the asserted equivalent.

## Two small primes

As at the fourth power, $j=2$ forces $n=pqUVc$ with $p<q$ small, $z^\eta<U<V\le z^{1-20\eta}$ primes, $UV>z$, and $c$ with all prime factors above $z$. Now $c=1$ gives $n\le z^{2-38\eta}<x/L^2$, and two factors exceed the size bound. Thus c is prime. Put $u=\log U/L$, $v=\log V/L$. For $s\ge0$ let $R(s)$ be the sum of $1/(UV)$ over these U,V with $1<u+v\le1+s$. Uniformly for $0\le s\le1/2$,
$$
 R(s)=\int_0^s\frac{\log(1/w)}{1+w}\,dw+o(1/J).
$$
Indeed, on $[\eta,1-20\eta]$ the reciprocal prime measure has interval discrepancy $O(1/(\eta L))$ from $du/u$ by Mertens. For fixed u the v interval has lower endpoint $\max(u,1-u)\ge1/2$ and upper endpoint $\min(1-20\eta,1+s-u)$. Replacing the inner sum by its integral costs $O((\log(1/\eta))/L)$ after summation in u. That integral, taken as zero on empty intervals, is uniformly Lipschitz in u. Thus partial summation costs $O(1/(\eta L))$ in the outer sum. Extending to $0<u<v<1$ costs $O(\eta\log(1/\eta))$ since for $u<\eta$ the v mass is $O(u)$ and for $u\ge\eta$ the upper strip has v mass $O(\eta)$. Setting $w=u+v-1$ gives the displayed integral by integrating u from w to $(1+w)/2$.

For $X=x/(pqUV)$, a prime c requires $X>z$, hence $u+v<1+\delta$, and its count is at most $(1+o(1))X/L$. Conversely $u+v\le1+\delta-3\eta$ implies $X\ge z^{1+\eta}$, so the count is $(1+o(1))X/L$ uniformly by the prime number theorem. The reciprocal sum over $p<q$ is asymptotic to $J^2/2$. Consequently, after normalization by $L/x$, this contribution is squeezed between $(1+o(1))(J^2/2)R(s)$ at $s=(\delta-3\eta)_+$ and $s=\delta$, up to negligible discarded terms. The two integrals differ by $O(\eta\log(1/\eta))=o(1/J)$, and the latter is $\delta\log(1/\delta)+O(\delta)$. This proves the transition formula.
