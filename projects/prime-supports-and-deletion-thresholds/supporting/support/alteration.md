# The constant up to the critical window, and the order at its centre

As in [the main proof](../../p16a-prime-supports.md), let $f=f(\pi(n)+t,n)$, $L=\log n$, $U=\log(n/t)$ and $J=\log L$. In the range $U\asymp\sqrt{LJ}$ put
$$
 h=U/\log U,\qquad M=\sqrt{LJ/2},\qquad H=L/M,\qquad
 g=(2M-U)/H.
$$
Thus $M/H=J/2$. We obtain the following refinements of the [transition estimates](transition.md).

* If $U/\sqrt{LJ}\to c$ for fixed $0<c<\sqrt2$, then
$$
 f\sim C(c)h,\qquad C(c)=\max\left(4,\max_{0\le x\le1}
 \frac{x}{1-2c^2x(1-x)}\right).
 \tag{1}
$$
In particular there is a second branch with $C(c)>4$, starting at $c>(2\sqrt2+\sqrt6)/4$.
* If $g=o(J)$ and $g+\frac12\log J\to+\infty$, then
$$
 (1-o(1))\frac{M}{g+\frac32\log J}\ \le f\ \le
 (1+o(1))\frac{M}{g+\frac12\log J}.
 \tag{2}
$$
Thus for $\log J=o(g)$ with $g>0$ the equivalent is $L/(2M-U)$, continuing the second branch of (1). When $U=\sqrt{2LJ}+o(H\log J)$ we have
$$
 (2/3-o(1))M/\log J\le f\le(2+o(1))M/\log J.
$$
The leading constant at this centre is still open.

## Alteration

In [the interval construction](critical.md) set $r=\lfloor H\rfloor$, $\mu=L/r$ and use intervals
$$
 (e^{\mu+j-1},e^{\mu+j}],\qquad -r\le j\le r,\quad j\in\mathbb Z .
$$
Let $N$ be the number of pool primes and $D$ the number of squarefree products of $r$ of them at most $n$. Then
$$
 \log N\le M+O(H),\qquad
 D\ge \frac{n}{r!}\left(\frac{c_0}{J}\right)^r
 \tag{3}
$$
for an absolute $c_0>0$. Indeed $\mu=M+O(J)$, and at least $(2r+1)^r/(2r^2+1)$ ordered tuples of indices sum to zero. This follows by symmetric unimodality of their sum distribution, preserved at each convolution with a centred interval by taking successive differences. For each such tuple the prime number theorem gives at least $n(c_1/\mu)^r$ ordered choices with no repeated prime, for some absolute $c_1>0$. Divide by $r!$ to get (3).

We use this construction only if $U/M$ stays above $1$ by a fixed amount and is bounded above. Then $\log D\ge L-M-o(M)$, so $D\gg t$ with ratio tending to infinity. Sample $m=\lceil 2t\rceil$ distinct products uniformly without replacement. For any integer $s\ge r$ the expected number of $s$-subsets of the pool supporting at least $s+1$ sampled products is at most
$$
 \binom Ns \binom m{s+1}
 \left(\frac{\binom sr}{D}\right)^{s+1}
 \le \exp\left((s+1)\left[M-U+r\log(sJ)+O(H)\right]\right).
 \tag{4}
$$
It suffices for the sum of these bounds to be $o(t)$, by the following alteration. If the subset originally supports $z$ products, charge $\binom z{s+1}$, which covers $(z-s)_+$. The first expression in (4) also bounds the expected **total charge** at size $s$, by counting choices of the products themselves. Use an outcome with $o(t)$ total charge. For every overloaded subset mark enough of its products to leave only $s$ on that subset. Deleting the union of the marks costs at most the total charge. Since $N=o(t)$, we can retain exactly $t+N$ products, and adjoin all singleton primes up to $n$ outside the pool. These cannot improve the excess.

For the second branch of (1), $1<U/M\to\sqrt2c<2$. Sum up to $S=\lfloor(1-\epsilon)L/(2M-U)\rfloor$ with small fixed $\epsilon>0$. We have $S\asymp H$, so $r\log(SJ)=M+o(M)$ and the exponent in (4) is at most $(1-\epsilon+o(1))L$. Thus the total charge is $o(t)$ and $f>S$. Letting $\epsilon$ decrease gives the lower bound because
$$
 \frac{L}{(2M-U)h}\longrightarrow\frac1{2\sqrt2c-2c^2}.
$$
The other branch and the upper bound are in [the transition proof](transition.md).

For (2) put $B=g+\tfrac32\log J$ and $S=\lfloor(1-\epsilon)M/B\rfloor$. Here $B\to\infty$ and $B=o(J)$. Now $\log(SJ)\le J/2+\frac32\log J+O(1)$, so the bracket in (4) is at most $H(B+O(1))$. The exponent is again at most $(1-\epsilon+o(1))L$, proving the lower bound.

## A smooth cofactor bound

Uniformly for $M/4\le y\le 4M$, $\log X=L-O(J^2M)$ and $X\le n$, the count of integers up to $X$ with all prime factors at most $e^y$ is bounded by
$$
 X\exp\left(-\frac Ly\left(\frac J2+\frac12\log J\right)+O(H)\right).
 \tag{5}
$$
Indeed, take $w=J/2+\frac12\log J$, $\alpha=w/y$. Rankin's bound is
$$
 X^{1-\alpha}\prod_{p\le e^y}(1-p^{-1+\alpha})^{-1}.
$$
The logarithm of the product is $O(1+\sum_{p\le e^y}p^{-1+\alpha})$ for $\alpha\le1/4$. Grouping by unit intervals of $\log p$ and using $\pi(x)\ll x/\log x$ bounds this by
$O(1+\sum_{j\le y+1}e^{\alpha j}/j)=O(H)$.
For $j\le y/2$ use $O(e^{w/2}\log y)$ and above $y/2$ use $O(e^w/w)$. The error from replacing $\log X$ by $L$ costs $O(J^3)=o(H)$.

## The upper estimate near the centre

Assume (2)'s hypotheses, fix $0<\epsilon<1/10$ and set
$$
 A=g+\tfrac12\log J,\qquad
 R=\lceil(1+\epsilon)M/A\rceil,\qquad s=\lceil J^2\rceil .
$$
In particular $R/H\to\infty$. Start with an arbitrary family of $\pi(n)+t$ integers in $[n]$. Discard members with more than $3H$ distinct prime factors. This costs $o(t)$ by the divisor bound
$$
 \#\{m\le X:\omega(m)\ge j\}\le X\frac{(J+O(1))^j}{j!},\qquad X\le n,
 \tag{6}
$$
since $3H\log(H/J)\sim3M>U$ with asymptotic ratio $3/2$. As in [the transition proof](transition.md), discard the $o(t)$ integers below $ne^{-2U}$ or divisible by $v^2$ for some $v>e^{2U}$. The log radical of each remaining integer is at least $L-6U$.

If fewer than $t/4$ remaining integers have largest prime factor at most $n^{3/4}$, pair the others disjointly at each largest prime. This gives $\gg t$ pairs, with both cofactors at most $n^{1/4}$. A fixed pair of cofactors is repeated at $\gg t/n^{1/2}\gg R$ different primes. Taking $\lfloor R/2\rfloor+1$ of these uses at most $\lfloor R/2\rfloor+1+6H\le R$ primes. In all cases a smaller supporting set for $R+1$ integers can be padded to size $R$.

Otherwise take $\gg t/H$ integers with largest prime factor at most $n^{3/4}$ and common number $q\le3H$ of distinct prime factors. Set
$$
 a=\left\lfloor s\left(1-\frac{q+\epsilon H/4}{R}\right)\right\rfloor,
 \qquad b=100.
$$
Here $a\sim s$. Order all prime factors of each integer in decreasing order, **including multiplicity**. Form the initial product $P'$ of this list, stopping at $a$ primes or as soon as its log reaches $3sM$, whichever comes first. The log radical ensures at least one stopping condition occurs. Its log is at most $3sM+3L/4$, so the remaining log radical is at least $L/5$. Form $Q'$ from the next $b$ prime factors or all the remaining ones if fewer. The largest $b$ remaining factors dominate the largest $b$ remaining distinct primes if that many remain, and otherwise their log sum dominates the full remaining log radical. Thus by averaging, $\log Q'\ge 5M$. Write each integer as $P'Q'C$.

Group by the stopping condition (reaching $3sM$ takes precedence) and dyadic ranges $[P,2P)$, $[Q,2Q)$ for $P',Q'$. The selected group still has at least $te^{-O(J)}$ members. Write $X=n/(PQ)$. We will bound the number of possible cofactors by $Xe^{-D}$ for a $D\ge0$ satisfying
$$
 \frac{\log P}{s}+D-U\gg_\epsilon HA.
 \tag{7}
$$
If the log threshold was reached use $D=0$, since $\log P\ge3sM-O(1)$ and $HA=o(M)$.

Otherwise $q\ge a$, since the initial product with $a$ factors would dominate the radical if $q<a$. Put $y=\log(2P)/a$. Then
$$
 \frac{L-6U}{q}\le y\le 3sM/a+O(1/a),
$$
so $M/4\le y\le4M$, and $\log Q'\le by$. All prime factors of $C$ have log at most $y$ because we took the first $a$ factors with multiplicity. Also $\log X=L-O(J^2M)$.

If $q>(1+\epsilon/4)H$, then $\omega(C)\ge q-a-b$ and (6) permits $D=(q/H)M-o(M)$. Thus
$$
 \frac{\log P}{s}+D\ge \left(\frac Hq+\frac qH\right)M-o(M)\ge (2+\kappa_\epsilon)M
$$
for some $\kappa_\epsilon>0$. This gives (7).

For $q\le (1+\epsilon/4)H$ use (5) with $D=Lw/y-O(H)$, where $w=J/2+\frac12\log J$. Since $1/s=o(HA/M)$,
$$
 \frac as\ge 1-\frac{1+\epsilon/2}{1+\epsilon}\frac{HA}{M}-\frac1s.
$$
The arithmetic-geometric mean inequality yields
$$
 \frac{\log P}{s}+D
 \ \ge\ 2\sqrt{(a/s)Lw}-O(H)
 \ \ge\ 2M+\tfrac H2\log J-\frac{1+\epsilon/2}{1+\epsilon}HA-o(HA).
$$
Indeed $(\log J)^2/J=o(1)$ and $A=o(J)$, $A\to\infty$, so the quadratic Taylor error is $o(HA)$. Since $U=2M+\frac H2\log J-HA$, this proves (7).

Pigeonhole $C$ to obtain a simple bipartite graph of pairs $(P',Q')$ on parts of sizes $P,Q$, with isolated vertices added if needed. Its density $\rho$ is at least $\exp(D-U-O(J))$. Since $\log Q\ge 5M-O(1)$ we have $\rho Q\gg s$. By averaging $\binom{\deg(P')}{s}$ and convexity, some $s$ vertices of the $Q$ side have at least $P(\rho/2)^s$ common neighbours. By (7) this exceeds $R$. Take these vertices and $\lceil(R+1)/s\rceil$ common neighbours. We get at least $R+1$ integers supported on at most
$$
 q+bs+a\lceil(R+1)/s\rceil
 \le R-\epsilon H/4+O(s)\le R
$$
primes, as required. Letting $\epsilon$ decrease finishes (2).
