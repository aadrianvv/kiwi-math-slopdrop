# Extending the same order through the other side of the transition

The answers in (1) and (3) of [the complementary range proof](../../p11c-complementary-range.md) also hold throughout
$$
      c_0yz\le x\le C_0 yz
$$
for any fixed $C_0>1$, allowing constants to depend on $C_0$. By monotonicity we need only upper bounds for $yz<n\le C_0yz$. Keep $\theta=n/(yz)$.

In the fixed-power range use a boundary divisor $d$ with $y< d<\theta y$. For integers with such a divisor use the identical sieve proof, with a single scale $t=1$, $d\le C_0y$, $a=n/d\le C_0z$. A prime $2<p\le V$ of $a$ still gives $dp\le z$, and each $q\mid d$ below $p/2$ gives $dp/q\in(y,z]$. This costs $O(yz/Y)$. In the absence of such a divisor, each interval divisor lies in $[\theta y,z]$ and is paired inside that interval. Squares are negligible. To replace the endpoint $\sqrt n$ by $\sqrt{yz}$, discard the case of a divisor between the two inclusive using exactly the double sieve in the proof of (1). Both factors now lie in $[\sqrt{yz},C_0\sqrt{yz}]$, still within $(y,z/V]$. The remaining even count is bounded by $H_{r/2}(C_0yz,y,\sqrt{yz})$, giving (1).

In the very large range first remove any case with a prime $P>z$. There can be only one, with cofactor $m<C_0y$. If an interval divisor occurs then $m>y$, and the count is $\ll\sum_{y<m\le C_0 y} yz/(mL)\ll yz/L$. Proceed as before to obtain a prime $P>z^{1/(2r)}$ occurring once, with $m=n/P<z$. Then
$$
             r=F(m)+\#\{d\mid m:d\ge\theta y\},
$$
where $F(m)$ counts divisors above $y$. In particular $F(m)\le r$.

First suppose that all prime factors of $m$ are below $\theta y$, so at most $C_0 y$. If $m$ has no divisor in $(y,\theta y)$ it is $y$-smooth, and $r=2F(m)$, already covered by the smooth estimate. Otherwise use the smallest divisor $q$ above $y$, so $y<q<C_0y$. Then $d=m/q$ is the $F(m)$th smallest divisor of $m$, $\Omega(d)\le r$, $d\le(C_0y)^r$, and $q$ has at most $r$ prime factors below $d$. The same sieve as in (6) bounds $\sum_m 1/m$ here by $O(1)$, now using $1/q\le1/y$ and $q\le C_0y$. This suffices after counting $P$.

Otherwise take $a$ to be the part of $m$ supported on primes strictly below $\theta y$, and $q_i$ the remaining distinct primes, with exponents $e_i$. Put $T=\tau(a), R=\prod(1+e_i)$ as in the main proof. Define
$$
 D_0=\#\{d\mid a:d\le y\},\qquad D_1=\#\{d\mid a:d<\theta y\}.
$$
Then $T\le F(m)\le r$ since there is a remaining prime, and
$$
                   r=2TR-D_0-D_1 .
$$
Thus the mixed term indexed by $D=D_1,\ G=D_1-D_0$ is on the list.

To bound the count by this term, partition the logarithms $t_i$ of primes of $a$ into unit cubes. A cube of lower corner $l$ costs $O(yz M(l,0)/(L\prod q_i^{e_i}))$ by the prime number theorem for $P$ and these primes. For a cube contributing to the given pattern take a witnessing point and its $\theta>1$. Choose sufficiently small $\epsilon>0$ with $2\epsilon<\log\theta$ such that exactly $D_0$ dot products are strictly below $Y+\epsilon$, and exactly $D_1$ are at most $Y+\log\theta-\epsilon$. This is possible even for equality to an original threshold, by the directions of the two inequalities. Multiply the logarithms by $\lambda=Y/(Y+\log\theta-\epsilon)$ and set $v=Y-\lambda(Y+\epsilon)$. These new coordinates satisfy precisely the two vector-count tests of the mixed integral, with the larger count at $Y$ and the smaller count at $Y-v$. In particular all new logarithms are at most $Y$ since every prime of $a$ was strictly below $\theta y$. The displacement and $v$ are bounded in terms of $C_0$. Applying the cube contraction of the main proof now bounds the original mass by a constant times the mixed integral, with bounded multiplicity since displacement is bounded. The $q_i$ are summed as before. This completes the extension.
