# The leading constants

With the notation in the counterexample, we can sharpen both estimates to
$$
  \frac{H_{11}(z^2,y,z)}{z^2}\sim C_2\frac{J}{L},
  \qquad
  \frac{H_{11}(z^4,y,z)}{z^4}\sim C_4\frac{J^2}{L}.
$$
The positive constants are
$$
 C_2=\frac12\left(\sum_{q\ \mathrm{prime}}q^{-10}
   +\int_{0<u<v<w<1,\ u+v\le1<u+w}
       \frac{du\,dv\,dw}{uvw}\right),
$$
$$
 C_4=\frac12\int_{0<u<v<1,\ u+v>1}
     \frac{1+\log(3-u-v)}{4-u-v}\,\frac{du\,dv}{uv}.
$$

## Reduction to full blocks

In the common upper-bound reductions we can discard any integer having a divisor $d\mid b$ with
$$
 z^{1-20\eta}\le d\le z^{1+20\eta}
$$
at a cost $o(x/L)$. Indeed, $d$ has a prime $Q>z^{1/20}$ by $\Omega(b)\le11$. The complementary product $n/d$ also has such a prime $P$, since $a\le y^{12}$ and $n/d\ge z^{1-20\eta}/L^2$. Use $P$ for the final prime count and keep $Q$ in the reciprocal sum. Given the remaining factors of $d$, the interval for $Q$ above $z^{1/20}$ has ratio at most $z^{40\eta}$, hence reciprocal prime sum $O(\eta+1/L)$. All assignments of factor positions and subsets cost only an absolute constant. The same calculation as for a single exceptional prime proves the claim.

Write $b=b_0 b_1$ where $b_0$ consists of the $j$ small primes, and let $h$ count the divisors of $b_1$ up to $z$, including 1. Each such divisor is below $z^{1-20\eta}$, hence remains below $z$ on multiplication by any divisor of $ab_0$. The number of interval divisors is exactly
$$
        (2^j h-1)\tau(a)+\kappa.
$$
Only the maximal $j$ matters at each endpoint, since the bounds for smaller $j$ lose a factor $J$ up to powers of $\log J$.

## The square endpoint

Here $j=1$. If $c=1$, then
$$
 z^{2-2\eta}< b_1\le z^2.
$$
Complementary divisors of $b_1$ have one member on either side of $z$, by the discarded band. There must be at least three primes in $b_1$ by the upper cutoff on each prime, so $h=\tau(b_1)/2$ is a power of two at least 4. The equation $(2h-1)\tau(a)+\kappa=11$ is impossible. Indeed if $h=4$, the only possible $\tau(a)$ is 1, forcing $\kappa=0$.

Thus $c>1$, so $ab<z$, and the complete-block argument forces $b$ to be a single small prime $p$. Also $c$ is a single prime $P>z$. The remaining condition is exactly $\tau(a)+\kappa=11$. Conversely we may count all such $a,p,P$ with $a\le y^{12}$, all primes of $a$ at most $y$, and $apP\le z^2$, since these integers really have eleven divisors in the interval. Any previously discarded examples thus reintroduced have negligible count. Uniformly $ap=z^{o(1)}$, so the count of $P$ is $(1+o(1))z^2/(2apL)$ by the prime number theorem. It remains to evaluate
$$
 S(y)=\sum_{\substack{a\le y^{12},\ q\mid a\Rightarrow q\le y\ \text{for primes }q\\
                 \tau(a)+\kappa=11}}1/a.
$$

Here $6\le\tau(a)\le11$. For any fixed exponent pattern having all exponents at least two, the convergent reciprocal sum allows passage to the limit by dominated convergence. Each fixed integer eventually has $\kappa=0$, so only $a=q^{10}$ survives among these patterns. For a pattern with exactly one exponent 1 write $a=rD$, $r$ prime and all exponents of $D$ at least two. Such a pattern cannot have $\tau(a)=11$, so $rD>y$. For each $D$, the reciprocal sum for $y/D<r\le y$ tends to zero and is bounded by $O(1+\log D)$ by the integer harmonic sum. This is summable against $1/D$ on each fixed pattern. Thus these terms vanish.

The only remaining pattern is $a=qrs$ with three distinct primes $q<r<s\le y$. We need $\kappa=3$, equivalent to $qr\le y<qs$. Writing $u,v,w$ for their logarithms to base $y$, this gives the integral in $2C_2$ by Mertens' estimate on $u\ge\epsilon>0$. Indeed the reciprocal prime measures on any compact subinterval of $(0,1]$ converge weakly to $du/u$, and all boundary hyperplanes are null. To see the convergence down to zero, take $u\le\epsilon<1/2$. The reciprocal sum for $s>y/q$ is $O(u+1/\log y)=O(u)$ and for $q<r\le y$ it is $O(1+\log(1/u))$. Each dyadic band $t/2<u\le t$ has bounded reciprocal mass by Mertens, hence the total omitted weight is $O(\epsilon(1+\log(1/\epsilon)))$. The integral satisfies the same bound. This proves $S(y)\to2C_2$, giving the first equivalent.

## The fourth-power endpoint

Now $j=2$. The equation $(4h-1)\tau(a)+\kappa=11$ forces $h=3,\ a=1$, since $h=1,2$ are impossible by the same calculation as for complete blocks with two or three primes. Thus $b_1$ consists of two primes $U<V$, with $UV>z$. Conversely we may count all
$$
 n=pqUVc,\qquad y<p<q\le z^\eta < U<V\le z^{1-20\eta},
 \qquad UV>z
$$
where the displayed letters other than $n,c$ are primes and $c\le X=z^4/(pqUV)$ has all prime factors above $z$. All such integers have eleven interval divisors, and their representations are unique.

Put $u=\log U/L,\ v=\log V/L,\ t=\log X/L$. We have $2<t<3$ and $t=4-u-v+O(\eta)$. Uniformly for $2\le t\le3$, the count of admissible $c\le z^t=X$ is
$$
 \frac{X}{L}\left(\frac{1+\log(t-1)}{t}+o(1)\right).
$$
Indeed $c$ is 1, a prime, or a product of two primes. The primes contribute the term $1/t$ by the prime number theorem. Grouping pairs by the smaller prime $R\in(z,\sqrt X]$ gives $\sum_R(\pi(X/R)-\pi(R)+1)$. The subtracted terms are $O(X/L^2)$, and applying the prime number theorem uniformly to $X/R$, then Mertens' estimate with partial summation, gives as coefficient
$$
 \sum_R\frac1{R(t-\log R/L)}
     =\int_1^{t/2}\frac{ds}{s(t-s)}+o(1)
     =\frac{\log(t-1)}t+o(1).
$$
The integrands and their first derivatives are uniformly bounded on the intervals of integration.

The reciprocal mass of $U,V$ in the indicated region is bounded. Indeed for $u\le\epsilon<1/2$ the reciprocal sum over $V>z/U$ up to $z$ is $O(u)$ as above, and summing over dyadic bands gives total $O(\epsilon)$. Away from zero Mertens' estimate gives the product measure $du\,dv/(uv)$ in the limit, with the moving upper cutoff harmless by the null boundary. We may therefore replace $t$ by $4-u-v$ in the coefficient and pass to the integral. The reciprocal sum over small $p<q$ is asymptotic to $J^2/2$, giving the asserted $C_4$.
