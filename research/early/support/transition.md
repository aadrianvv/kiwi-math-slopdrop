# The transition, sharpened by grouping according to the number of prime factors

We extend the last section of [the dense proof](dense.md). In its notation, suppose $U\sim cW$ for a fixed $0<c<\sqrt2$. Put
$$
 C(c)=\max\left(4,\max_{0\le x\le1}
                  \frac{x}{1-2c^2x(1-x)}\right).
$$
Then
$$
 (4-o(1))h\le f(\pi(n)+t,n)\le(C(c)+o(1))h,
 \qquad h=U/\log U\sim2c\sqrt{L/J}.
$$
In particular
$$
 f(\pi(n)+t,n)\sim4h
 \quad\text{for}\quad
 0<c\le\frac{2\sqrt2+\sqrt6}{4}.
$$
Indeed, the derivative of the inner ratio has sign $1-2c^2x^2$, giving the inner maximum $1$ for $c\le1/\sqrt2$, and $1/(2\sqrt2 c-2c^2)$ otherwise.

The second lower construction of the dense proof applies unchanged. For the upper bound fix $K>C(c)$, and take $R=\lceil Kh\rceil$. The strict inequality gives
$$
 \max_{0\le x\le1}(2c^2x(1-x)+x/K)<1.
$$
Choose $\delta>0$ sufficiently small that
$$
 2c^2(x+\delta)(1-x+4\delta)+\frac{x+\delta}{K}<1-4\delta
           \qquad (0\le x\le1),
 \qquad 4(1+\delta)<K.
 \tag{1}
$$
Here $Uh\sim 2c^2L$. The elementary divisor tail bound in the dense proof gives, for fixed $y>0$, uniformly for $1\le X\le n$,
$$
 \#\{m\le X:\omega(m)\ge yh-O(1)\}
     \le X\exp(-(y+o(1))U).                                      \tag{2}
$$
Indeed the reciprocal sum of the primes is at most $J+O(1)$, and $h\log(h/J)\sim U$.

Discard the $o(t)$ integers with more than $(1+\delta)h$ distinct prime factors by (2). Also discard integers at most $ne^{-2U}$ and multiples of $v^2$ for any $v>e^{2U}$, costing another $o(t)$ integers. Every remaining integer $m$ satisfies $m/\operatorname{rad}(m)\le e^{4U}$, by rounding half of each prime exponent down. Thus its log radical is at least $L-6U$.

If fewer than $t/4$ remaining integers have largest prime factor at most $n^{3/4}$, then at least $\pi(n)+t/2$ integers are of the form $pa$ with $p>n^{3/4}$ and $a\le n^{1/4}$. Pairing disjointly at each $p$ yields at least $t/4$ pairs. Since $t/n^{1/2}\gg R$, some fixed pair of cofactors is repeated at more than $R$ distinct primes. Choose $\lfloor R/2\rfloor+1$ such primes. Together with both cofactor supports these use at most $\lfloor R/2\rfloor+1+2(1+\delta)h\le R$ primes and support more than $R$ integers.

Otherwise, for some $x\in[0,1]$ from a fixed finite collection, $\gg t$ remaining integers have largest prime factor at most $n^{3/4}$ and
$$
 xh\le\omega(m)\le(x+\delta)h.
$$
To obtain the collection, cover $[0,1+\delta]$ by intervals $[x,x+\delta]$ with finitely many left endpoints, including zero and one. Put $z=1-x+4\delta$. Choose a large fixed integer $s$ and set
$$
 a=\left\lceil (2c^2(x+\delta)z+\delta)s\right\rceil,
 \quad\text{so}\quad
 a/s+(x+\delta)/K<1-\delta.
$$

For each selected $m$, let $A$ be the shortest initial product of its distinct prime factors in decreasing order with $\log A\ge szU$. This uses at most $a$ primes. Indeed, if that many primes are present the largest $a$ have log sum at least $a(L-6U)/((x+\delta)h)>szU$ by the choice of $a$, and otherwise all factors suffice. Also $\log A\le 3L/4+szU$ by minimality. The unused log radical is therefore at least $L/5$. Let $B$ be the next block of distinct prime factors until reaching $\log B\ge zU$. This uses at most a constant $b$ by the same averaging argument, choosing e.g. $b>20c^2(x+\delta)z+1$.

Write $m=ABC$. Group by dyadic ranges $[P,2P),[Q,2Q)$ of $A,B$, losing a factor $O(L^2)$. For the selected ranges the cofactor $C\le n/(PQ)$ has at least $xh-a-b$ distinct prime factors. Thus there are at most
$$
 \frac{n}{PQ}\exp(-(x+o(1))U)
$$
possible cofactors by (2) or trivially when $x=0$. Pigeonholing a common cofactor produces a simple bipartite graph on $P,Q$ vertices with density
$$
 \rho\ge \exp(-(1-x+\delta)U)
$$
for large $n$, since $J=o(U)$. The two parts are the integer ranges for the products $A,B$, respectively. We have $P\ge e^{szU}/2$ and $Q\ge e^{zU}/2$. Some $s$ vertices on the $B$ side have at least $(\rho/2)^s P\gg R$ common neighbors. Indeed, average the binomial coefficient of degree choose $s$ over the $A$ side and use convexity and $\rho Q\gg s$. Take these $s$ vertices and $\lceil(R+1)/s\rceil$ common neighbors. This yields at least $R+1$ integers whose total support, including the cofactor, is at most
$$
 (x+\delta)h+bs+a\lceil(R+1)/s\rceil\le R
$$
for large $n$. Padding to exactly $R$ primes finishes the proof.
