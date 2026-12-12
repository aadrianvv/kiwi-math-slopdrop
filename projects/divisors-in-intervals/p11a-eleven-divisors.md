# The order conjectured for eleven divisors depends on the upper endpoint

Kevin Ford, [*The distribution of integers with a divisor in a given interval*, Annals of Mathematics 168 (2008), 367–433](https://arxiv.org/pdf/math/0401223), writes
$$
 H_r(x,y,z)=\#\{n\le x:\#\{d\mid n:y<d\le z\}=r\}.
$$
At the end of §5, p. 399, he conjectures that, for each fixed $r\ge1$, throughout $y^{10}\le z\le x^{1/2}$,
$$
 \frac{H_r(x,y,z)}x\asymp \frac{Q_r(\log\log y,\log\log z)}{\log z}
$$
for some polynomial $Q_r$. See also open problem (ii) in §1.6.

The [older estimates at ten divisors](supporting/ford/PRIORITY.md#the-polynomial-obstruction-at-ten-divisors-is-implicit-in-prior-work) already imply failure of the polynomial prediction. Here we show that even an arbitrary function of $y,z$ fails for eleven divisors. Let $z$ tend to infinity through integers, and put
$$
 L=\log z,\qquad J=\log L,\qquad y=J^{100}.
$$
We show that
$$
 \frac{H_{11}(z^2,y,z)}{z^2}=\frac{J^{1+o(1)}}{L},
 \qquad
 \frac{H_{11}(z^4,y,z)}{z^4}=\frac{J^{2+o(1)}}{L}.
$$
Thus even comparison to an arbitrary function of $y,z$ alone is impossible. The proof uses only standard prime estimates.

## Lower bounds

Put $\eta=J^{-30}$ and call primes in $(y,z^\eta]$ small. Their reciprocal sum is $J+O(\log J)$ by Mertens' estimate. For $x=z^2$, use integers
$$
 n=2^{10}pP
$$
with $p$ small and $P$ a prime in $(x/(2\cdot2^{10}p),x/(2^{10}p)]$. Then $P>z$ and the eleven divisors are $2^j p$ for $0\le j\le10$. This gives $\gg xJ/L$ integers by the prime number theorem.

For $x=z^4$, use
$$
 n=pq uvP
$$
with small primes $p<q$, primes $z^{0.6}<u<v\le z^{0.7}$, and prime $P\in(x/(2pquv),x/(pquv)]$. Again $P>z$, and the allowed divisors consist of a divisor of $pq$ times one of $1,u,v$, with 1 itself excluded. Indeed $p q v\le z$ whereas $uv>z$. There are $4\cdot3-1=11$ such divisors. Distinct choices give distinct integers by the disjoint ranges. The sum of $1/(uv)$ is bounded below by an absolute positive constant by Mertens' estimate. The prime number theorem for $P$ therefore produces $\gg xJ^2/L$ integers.

## Common reductions for both upper bounds

We may discard $n\le x/L^2$. Also discard integers divisible by some $p^h>z$ with $h\ge2$, at a cost
$$
 \le x z^{-1/4}\sum_{p}\sum_{h\ge2}p^{-3h/4}\ll x z^{-1/4}.
$$
Factor a remaining integer counted by $H_{11}$ as $n=a b c$, with the prime factors of $a,b,c$ respectively in $[2,y],(y,z],(z,\infty)$. We have
$$
 a\le y^{12},\quad \Omega(b)\le11,\quad \Omega(c)\le3,
$$
where $\Omega$ counts with multiplicity. Indeed if $a>y^{12}$, multiply its prime factors successively, starting with the empty product. The first partial product exceeding $y$ is at most $y^2$; the next eleven products are available and at most $y^{13}<z$ for large $z$. This would give at least twelve divisors. Each prime power dividing $b$ contributes one of the eleven divisors by the initial exclusion. The bound on $c$ follows from $n\le z^4$.

We count by leaving one prime $P>z^{1/20}$ to the end. Such a prime exists by the size of $n$ and these bounds. Choose it in $c$ whenever possible. With the other factors having product $m$, the prime number theorem gives at most $O(x/(mL))$ choices, since either $x/m\ge z^{1/20}$ or no choices exist. In the case $c=1$ there are at least two prime factors of $b$, counted with multiplicity, above $z^{1/20}$. Otherwise $n\le y^{12}z^{1+10/20}<x/L^2$.

The reciprocal sum for $a$ is $O(\log y)=O(\log J)$, that of each prime of $c$ is $O(1)$ over $(z,z^4]$, and that of each prime of $b$ is $O(J)$. The total count of remaining integers having a repeated prime factor in $b$ is $o(x/L)$. Indeed we can leave a prime $P$ to the end while keeping two copies of that factor among the others, unless it is the only factor above $z^{1/20}$ apart from its repetitions. Repetitions above $z^{1/20}$ cost $O(xz^{-1/20})$ directly by summing reciprocals of squares. For smaller repeated primes the gain is $\sum_{p>y}p^{-2}\ll1/y$ in the reciprocal sum, giving $O((x/L)(\log J)J^{11}/y)$.

We may likewise exclude any prime of $b$ above $z^{1-20\eta}$, at a cost $o(x/L)$. Keep that prime in the reciprocal sum, leaving a different prime $P$ to the end as justified above. The exceptional interval has reciprocal prime sum $O(\eta+1/L)$ by Mertens' estimate with its classical error term. This gives a count $O((x/L)(\log J)J^{11}(\eta+1/L))$.

Consequently $b$ is squarefree with no such exceptional prime. Write $j$ for the number of its small prime factors. If $j\ge4$, the nonempty products of four of them already supply 15 divisors. If $j=3$ and there is a further prime factor of $b$, the same is true since $z^{3\eta}z^{1-20\eta}\le z$.

## A complete block of divisors

Whenever $ab\le z$, write $l=\omega(b)$, $\tau(a)=\#\{d:d\mid a\}$, and $\kappa=\#\{d:d\mid a,\ d>y\}$. The number of divisors in the interval is then exactly
$$
                  (2^l-1)\tau(a)+\kappa.
$$
This cannot equal 11 if $l\ge2$. For $l\ge4$ it exceeds 11. For $l=3$, one would need $\tau(a)=1$, which forces $\kappa=0$. For $l=2$ the only possibility from $0\le\kappa<\tau(a)$ is $\tau(a)=3,\kappa=2$, but then $a$ is a square of a prime at most $y$, so $\kappa\le1$.

In particular $j=3$ without any further prime in $b$ is impossible since $y^{12}z^{3\eta}<z$. This proves $j\le2$ at either endpoint.

## The endpoint obstruction

Now suppose $x=z^2$. When $c>1$, automatically $ab<z$, so $j\le1$ by the complete-block argument. If $c=1$ and $j=2$, there must be at least three other primes in $b$. Otherwise
$$
 n\le y^{12} z^{2\eta}z^{2(1-20\eta)}<z^2/L^2,
$$
contrary to the restriction. But each of three other primes multiplied by any divisor of the two small primes gives four divisors in the interval. These twelve divisors are distinct, a contradiction. Thus $j\le1$ at this endpoint.

Finally the reciprocal prime sum over $(z^\eta,z]$ is $O(\log J)$. Summing over the other factors while leaving $P$ to the end therefore gives
$$
 H_{11}(x,y,z)\ll (x/L)(\log J)^{12}
 \begin{cases}
 J&x=z^2,\\
 J^2&x=z^4.
 \end{cases}
$$
Combined with the lower bounds, this proves both asserted orders on the logarithmic scale.

See the [asymptotic equivalents](supporting/ford/precise.md) and [priority notes](supporting/ford/PRIORITY.md).

The [infinite family](supporting/ford/family.md) gives arbitrarily large gaps in the powers of the iterated logarithm.

The [uniform order formula](p11b-long-intervals.md) gives a replacement in the range of the conjecture for all fixed multiplicities and sufficiently large $y$. See also the [finite test](supporting/ford/criterion.md) and [transition above the square](supporting/ford/transition.md).
