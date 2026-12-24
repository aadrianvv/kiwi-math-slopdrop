# Arbitrarily large differences in the powers of the iterated logarithm

Fix an integer $k\ge2$ and $A\ge2$ and put
$$
 r=3\cdot 2^k-1,\qquad L=\log z,\quad J=\log L,\quad y=J^A .
$$
We extend the [eleven-divisor obstruction](../../p11a-eleven-divisors.md) to
$$
 \frac{L H_r(z^2,y,z)}{z^2}=J^{\max(\lfloor k/2\rfloor,k-A)+o(1)},
 \qquad
 \frac{L H_r(z^4,y,z)}{z^4}=J^{k+o(1)}.                          \tag{1}
$$
In particular one can achieve arbitrarily large gaps in the exponents by fixing $A$ sufficiently large for each $k$.

## Upper estimates

Use the prime estimates and factorization $n=abc$ of the first proof. Take $\eta=J^{-10r}$ and keep $x/L^2<n\le x$. Discard the same exceptional prime powers above $z$. Now $a\le y^{r+1}$ by the partial-product argument, $\Omega(b)\le r$ and $\Omega(c)\le3$. Discard integers with a repeated prime above $z^\eta$ at cost $O(x z^{-\eta})$. As in [the band argument](precise.md), we can discard any $n$ having a divisor $d\mid b$ with $z^{1-3r\eta}\le d\le z^{1+3r\eta}$ at cost $o(x/L)$. Indeed both $d$ and $n/d$ must have a prime above $z^{1/(4r)}$, since $d$ consists of at most $r$ prime factors and $n/d$ either has a factor above $z$ or is bounded by $y^{r+1}$ times a product of at most $r$ primes. Keep one such prime in $d$ for the reciprocal sum, giving $O_r(\eta+1/L)$, and count the prime in the complement last using the prime number theorem. The other positions have reciprocal sum in product $O_{r,A}(J^r\log J)$.

Factor $b=P_0 D b_1$. Here $P_0$ is the product of the $j$ primes in $(y,z^\eta]$ occurring to exponent one, $D$ consists of all powers of the remaining primes there, and $b_1$ consists of the larger primes of $b$. Write $h$ for the number of divisors of $b_1$ at most $z$ and $\Delta$ for the number of divisors of $a$ at most $y$. Then
$$
            2^j h\tau(a)\tau(D)-\Delta=3\cdot2^k-1.             \tag{2}
$$
Indeed every included divisor of $b_1$ can be multiplied freely by divisors of $aP_0 D$ by the excluded band. Exactly $\Delta$ products fail the lower cutoff.

We must have $j\le k$. Otherwise $(2^j-1)\tau(a)\le r$ forces $\tau(a)=1$ and then (2) is impossible by divisibility. For a given $j$, the upper bound on the count is
$$
       (x/L)\, J^{j+o(1)}
$$
by leaving one prime above $z^{1/(4r)}$ to the end. Such a prime exists by size, and each other prime above $z^\eta$ contributes only $O_r(\log J)$ in reciprocal weight. The reciprocal sum for $D>1$ is $O_r(1/y)$ since every exponent is at least two and $\Omega(D)\le r$. Thus the bound gains a factor $J^{-A}$ for $D>1$.

For $x=z^2$ it remains to consider $D=1$. Here $h$ is a power of two. When $c>1$ all divisors of $b_1$ are below $z$. Otherwise $z^{2-2r\eta}<b_1\le z^2$, so exactly one divisor of each complementary pair lies below $z$ by the excluded band. Recall that $b_1$ is squarefree. Put $2^l=2^j h$. The case $l=0$ already has $j=0$. Otherwise (2) reads
$$
          2^l\tau(a)=3\cdot2^k+\Delta-1.
$$
The same argument bounding $j$ gives $l\le k$. We cannot have $a=1$ since $3\cdot2^k$ is not a power of two. Thus $\Delta\ge2$ by the prime factors of $a$, and for a positive integer $t$ we have
$$
 \Delta=1+t2^l,\quad \tau(a)=3\cdot2^{k-l}+t,\quad
          t(2^l-1)\le3\cdot2^{k-l}-1.
$$
This forces $l\le\lfloor(k+1)/2\rfloor$. For odd $k=2d+1$ and $l=d+1$ it forces $t=1$. In this case $\tau(a)$ is odd, $\Delta<\tau(a)$, and $a$ is a square above $y$. Its reciprocal sum is $O(y^{-1/2})$, giving the required loss of at least one power of $J$. This proves both upper bounds.

## Matching constructions

At $x=z^4$ use the same two primes in $(z^{0.6},z^{0.7}]$ as in the original construction and $k$ distinct primes in $(2y,z^\eta]$ in place of two. Any divisor of the latter product can be multiplied by either of the former primes or by one. Only the empty choice is excluded below. A final prime above $z$ gives $\gg x J^k/L$ as before.

At $x=z^2$, use $k$ such distinct small primes together with $q^2$ for a prime $y<q\le2y$, then one final prime above $z$. There are $3\cdot 2^k-1$ allowed divisors. The reciprocals of the squares sum to order $1/(y\log y)$, giving exponent $k-A$.

Finally set $d=\lfloor k/2\rfloor$, $t=2$ for even $k$ and $t=4$ for odd $k$. Put
$$
 u=(3\cdot2^{k-d}+t)/2,\qquad v=1+t2^d-u .
$$
Here $1\le v\le u$. Take $a=2^{u-1}p$ with prime $y/2^v<p\le y/2^{v-1}$. For large $y$ exactly $u+v$ divisors are at most $y$, and $\tau(a)=2u$. Multiply by $d$ distinct primes in $(2y,z^\eta]$ and a final prime above $z$. The total number of allowed divisors is $2^d(2u)-(u+v)=r$. The sum of reciprocals of these $a$ is $\gg_k1/\log y$. In both constructions at the square endpoint all factors before the final prime have product $z^{o(1)}$, so the final prime can be chosen between half its maximal possible value and that value. Unique factorization and the prime number theorem give the lower bounds, completing (1).
