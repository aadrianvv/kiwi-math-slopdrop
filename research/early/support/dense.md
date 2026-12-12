# An equivalent at the dense end beyond constant powers of the logarithm

Write $L=\log n$, $J=\log L$, $W=\sqrt{LJ}$, $t=k-\pi(n)$, $U=\log(n/t)$. Suppose
$$
 J=o(U),\qquad U=o(W).
$$
Then
$$
 \boxed{\displaystyle
 f(k,n)\sim\max\left\{\frac{U}{\log(U/J)},\frac{4U}{\log U}\right\}.}                 \tag{1}
$$
The two terms arise from distinct examples. Write $r=U/\log(U/J)$, $h=U/\log U$, and $M=\max(r,4h)$. Here $h\le r$, $\log r\sim\log h\sim\log U$, and $Ur=o(L)$. The last assertion is immediate for $U\le L^{1/3}$, and above this cutoff follows from $\log(U/J)\gg J$ and $U^2=o(LJ)$.

## Lower bounds

Fix $0<\epsilon<1/10$. Let $a=\lfloor(1-\epsilon)r\rfloor$, and consider squarefree products $d$ of $a$ primes in
$$
 [r^2,\exp(L/(4r))].
$$
The reciprocal sum of the allowed primes is $\gg J$ by Mertens' estimate, since $\log r\le(1/2+o(1))J$. Selecting primes successively and avoiding previous choices loses at most $a/r^2=o(1)$ from the sum at each step. Thus
$$
 \sum_d d^{-1}\ge (cJ)^a/a!
$$
for an absolute $c>0$. Form integers $d p q$, with primes $n^{1/10}<p\le n^{1/5}$ and $n/(2dp)<q\le n/(dp)$. They are all distinct since $d\le n^{1/4}$, the primes of $d$ are below $n^{1/10}$, and $q>\sqrt n$. All involved primes are at most $n^{9/10}$. By the prime number theorem and Mertens' estimate these integers number at least
$$
 \gg \frac nL\frac{(cJ)^a}{a!}
 \ge n\exp(-(1-\epsilon+o(1))U),
$$
since $a\log(a/J)=(1-\epsilon+o(1))U$ and $J+a=o(U)$. This exceeds $t+\pi(n^{9/10})$. Take exactly that many of the products and all singleton primes $n^{9/10}<p\le n$. Every positive-excess family includes a product, so $f(k,n)\ge a$.

For the second bound let $b=\lfloor(1-\epsilon)h\rfloor$. Split the first $2b$ primes into two disjoint sets of $b$ primes with products $A,B$. Both products are at most $\exp((1-\epsilon+o(1))U)$ by the prime number theorem. Choose $t+2b$ distinct primes $p>\sqrt n$ at most $n/\max(A,B)$, possible since $J=o(U)$. Use both $pA,pB$ for each, and include every singleton prime up to $n$ except the chosen primes and those dividing $AB$. The cardinality is $\pi(n)+t$. Any positive-excess family needs both types of product, so its support includes the $2b$ small primes. If it uses $s$ chosen large primes, it has at most $2s$ products, and the singleton primes cannot contribute positive excess. Thus $s>2b$, and the support has at least $4b+1$ primes.

## Upper bound

We will obtain exactly $R=\lceil(1+3\epsilon)M\rceil$ primes supporting at least $R+1$ members of an arbitrary family of size $k$. We use the elementary tail bound
$$
 \#\{m\le x:\omega(m)\ge j\}\le
 \frac{x}{j!}\Big(\sum_{p\le x}1/p\Big)^j,
$$
by counting squarefree divisors with $j$ prime factors. Discard all integers having more than $(1+\epsilon)r$ distinct prime factors. This removes at most $n\exp(-(1+\epsilon+o(1))U)=o(t)$ integers, by the same calculation as for the first lower bound.

Choose a real $d\to\infty$ so slowly that $d\le r$ and $dUr=o(L)$. Call primes above $Y=\exp(dU)$ large. A remaining integer with no large prime is at most $Y^{(1+\epsilon)r}$ **if squarefree**. For general integers, its radical is at most that value. There are $n^{o(1)}$ such radicals, and each can underlie at most
$$
 (1+L/\log 2)^{(1+\epsilon)r}=n^{o(1)}
$$
integers, since $Jr=o(L)$. Hence this case contributes $o(t)$ integers.

Suppose at least $t/4$ remaining integers have two distinct large primes. For each take its two largest prime divisors $p,q$ and write it as $cpq$. Group by dyadic intervals $[P,2P),[Q,2Q)$ for $p,q$, losing a factor $O(L^2)$, then pigeonhole the cofactor $c\le n/(PQ)$. For a single cofactor the pairs are edges of a simple bipartite graph on at most $2P$ and $2Q$ vertices, even if some primes occur in the cofactor. Using separate copies and padding the parts if necessary, the density is at least $\rho=\exp(-2U)$ since $J=o(U)$. Both parts have size at least $Y/2$ after padding. Let $s=\lfloor\sqrt d\rfloor$. Some $s$ vertices in the first part have at least $(\rho/2)^s$ times the second part size in common neighbors. Indeed, average the binomial coefficient of degree choose $s$ over the second part and use convexity and $\rho P\gg s$. Since $(\rho/2)^sY\gg R$, take a complete rectangle of dimensions $s$ by $\lceil(R+1)/s\rceil$. This supports at least $R+1$ integers with at most
$$
 (1+\epsilon)r+s+\lceil(R+1)/s\rceil\le R
$$
primes. Pad arbitrarily to $R$.

Otherwise at least $\pi(n)+t/2$ integers have exactly one large prime divisor $p$. Those divisible by $p^2$ number $O(n/Y)=o(t)$, so we can write the others as $pc$ with only small primes in $c$. We need a sharper bound on $\omega(c)$, and handle multiplicities as follows. Every such $c$ has radical at most $Y^{(1+\epsilon)r}$. If $c> Z=\exp(10dUr)$, then $c/\operatorname{rad}(c)>\exp(8dUr)$. It follows that $c$ is divisible by a square $v^2$ with $v>\exp(4dUr)$, by taking half of each prime exponent rounded down. The number of integers so lost is at most $n\sum_{v>\exp(4dUr)}v^{-2}=o(t)$.

For the remaining cofactors $c\le Z$, put $j=\lfloor(1+\epsilon)h\rfloor+1$. By a reciprocal-sum version of the same divisor bound,
$$
 \#\{pc\le n:c\le Z,\ \omega(c)\ge j\}
 \le n\sum_{\substack{c\le Z\\\omega(c)\ge j}}\frac1c
 \le n(1+\log Z)\frac{(\sum_{p\le Z}1/p)^j}{j!}
 =o(t).
$$
Indeed $\log\log Z=O(\log U)$, so the logarithm of the factor multiplying $n$ is at most $-(1+\epsilon+o(1))U$.

There remain at least $\pi(n)+t/3$ integers of the form $pc$ with $\omega(c)\le(1+\epsilon)h$ and $c\le Z$. Pair them disjointly at each large prime, obtaining at least $t/6$ pairs. Since $Z^2=n^{o(1)}$, there is a fixed pair of distinct cofactors repeated at $\gg t/Z^2$ distinct large primes. Choose $\lfloor R/2\rfloor+1$ of these primes. Together with the two cofactor supports they use at most
$$
 \lfloor R/2\rfloor+1+2(1+\epsilon)h\le R
$$
primes and support more than $R$ integers. Padding to $R$ completes the proof.

## The beginning of the transition

The same equivalent extends to $U\sim cW$ for any fixed $0<c<\sqrt{3/8}$, where it simplifies to
$$
 f(\pi(n)+t,n)\sim4h\sim8c\sqrt{L/J}.
$$
In this regime $r\sim h$ and $Ur\sim 2c^2 L$. The second lower bound applies unchanged. We modify the upper bound by allowing a vertex of the bipartite graph to represent a product of several prime factors.

Fix $2c^2<\beta<3/4$. Take $\epsilon>0$ sufficiently small in terms of $c,\beta$ that $2(1+\epsilon)^2c^2<\beta$. As before discard integers with more than $(1+\epsilon)r$ distinct prime factors. Also discard integers at most $ne^{-2U}$ and multiples of $v^2$ for any $v>e^{2U}$, costing $O(ne^{-2U})=o(t)$ integers. Every remaining integer $m$ satisfies $m/\operatorname{rad}(m)\le e^{4U}$, by rounding half of each prime exponent down. Thus its log radical is at least $L-6U$.

If fewer than $t/4$ remaining integers have largest prime factor at most $n^{3/4}$, then at least $\pi(n)+t/2$ integers have the form $pa$ with $p>n^{3/4}$ and $a\le n^{1/4}$. Pairing disjointly at each $p$ yields at least $t/4$ pairs. Since $t/n^{1/2}\gg R$, some fixed pair of cofactors is repeated at more than $R$ distinct primes. The repeated-pair argument applies with cofactor support sizes at most $(1+\epsilon)r\sim(1+\epsilon)h$.

Otherwise fix a large integer $s$ independent of $n$, chosen so that
$$
 a=\lceil\beta s\rceil<3s/4.
$$
For each of at least $t/4$ remaining integers with largest prime at most $n^{3/4}$, let $A$ be the shortest initial product of its distinct prime factors in decreasing order with $\log A\ge(1+\epsilon)sU$. This uses at most $a$ primes. Indeed the largest $a$ factors have log sum at least $a(L-6U)/((1+\epsilon)r)$ when that many are present, and otherwise all factors suffice. Also $\log A\le 3L/4+(1+\epsilon)sU$ by minimality. The unused log radical is therefore at least $L/5$ for large $n$. Let $B$ be the next block of distinct prime factors until reaching $\log B\ge(1+\epsilon)U$. This uses at most 20 factors by the same averaging argument, since $20(L/5)/((1+\epsilon)r)>(1+\epsilon)U$.

Write $m=ABC$. As before group by dyadic ranges of $A,B$, then pigeonhole the cofactor $C$, obtaining a simple bipartite graph of density $\rho\gg e^{-U}/L^2$. The padded part sizes for $A,B$ are at least $\exp((1+\epsilon)sU)/2$ and $\exp((1+\epsilon)U)/2$, respectively. Some $s$ vertices on the $B$ side have $\gg(\rho/2)^s\exp((1+\epsilon)sU)\gg R$ common neighbors. Take these and $\lceil(R+1)/s\rceil$ common neighbors. This yields at least $R+1$ integers whose total support, including the cofactor, is at most
$$
 (1+\epsilon)r+20s+a\lceil(R+1)/s\rceil \le R
$$
for large $n$, by $r\sim h$, $R\sim4(1+3\epsilon)h$ and $a/s<3/4$. Padding to exactly $R$ finishes the proof.

The [grouping argument](transition.md) extends the equivalent through $c=(2\sqrt2+\sqrt6)/4$ and gives matching order for every fixed $0<c<\sqrt2$.
