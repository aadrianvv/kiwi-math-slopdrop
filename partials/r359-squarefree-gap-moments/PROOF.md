# Moments below 4.1 for gaps between squarefree numbers

> **Research draft.** Not independently reviewed. No claim of priority or formal verification.

Let $s_1<s_2<\cdots$ be the positive squarefree integers and $d_h$ the density of $n$ such that $n,n+h$ are consecutive squarefree integers. For every $0\le\alpha<4.1$,

$$
 \lim_{X\to\infty}\frac1X\sum_{s_i\le X}(s_{i+1}-s_i)^\alpha
 = B(\alpha):=\sum_{h\ge1}h^\alpha d_h\in(0,\infty).
$$

This is progress on [Erdős Problem 145](https://www.erdosproblems.com/145), not a proof for arbitrary moments. [Chan, *On moments of gaps between consecutive square-free numbers*](https://arxiv.org/pdf/2310.08448), Moscow Journal of Combinatorics and Number Theory **12** (2023), 287–295, proves the formula for $\alpha<15/4$, following Huxley's $\alpha<59/16$. A separate [unreviewed research draft](https://github.com/1337isnot1337/solved-conjectures/commit/07d91d247e295de6e28b8a7afc7fcada6dd60965) reports a range up to 4.005; its [discussion](https://github.com/1337isnot1337/solved-conjectures/issues/1270) also describes an incomplete 4.015 comparison. We do not rely on that work.

The key is to count **pairs of different gaps sharing a triple of primes**, instead of single occurrences of such triples. Proportional cofactor vectors are controlled by a graph of small rational ratios, counting the factorizations of a two-edge product. Except for at most one ratio, every shared-prime ratio in a given pair occurs just once. This allows us to localize the shared triples to narrow boxes on the prime axis. In these boxes we bound a weighted sum over short integral normals by an approximate congruence. In the complementary range we count rational points near a family of curves. For larger primes we use pairs, including a congruence coming from the classical Roth differencing identity for close square divisors (compare [Pandey, §2.4](https://arxiv.org/pdf/2401.13981)). The last transition uses a three-point determinant after solving a congruence. We use no previous moment estimate. The two substantial analytic inputs are the 1992 maximum-gap result of Filaseta and Trifonov and the Huxley–Sargos derivative estimate recorded as Proposition 2 of Chan. No computational verification is required.

## 1. Disjoint windows

For a sufficiently large power of two $H$, let $G(x,H)$ count consecutive gaps in $(H,2H]$ with both endpoints in $(x/2,x]$. We prove the uniform estimate

$$
 G(x,H)\ll_\epsilon x H^{-4.1+\epsilon}\qquad(\epsilon>0). \tag{1}
$$

By the maximum-gap bound of Filaseta and Trifonov (as in Chan, §2), we can assume $H\ll x^{1/5}\log x$. Each gap supplies the first $H$ nonsquarefree integers in its interior as a window $(n,n+H]$; these windows are disjoint.

Put $P_0=H\log H/4$. At most

$$
 H\sum_p p^{-2}+\pi(P_0)
 \le H(\pi^2/8-3/4)+(1/4+o(1))H<3H/4
$$

positions are divisible by a prime square with prime below $P_0$, by summing over 2 and odd integers $\ge3$ and using the prime number theorem. The windows containing any multiple of a prime square with prime above $H^5$ number at most $\sum_{p>H^5}x/p^2\ll xH^{-5}$. In the remaining windows choose one witnessing prime per eligible position, so at least $H/4$ distinct positions are assigned primes in $[P_0,H^5]$. The primes are distinct since $p^2>H$. Among at most $10\log H$ dyadic bands $[P,2P)$ there is one with at least

$$
 s=H/(40\log H)
$$

assigned positions. Fix such a band, $P_0/2\le P\le H^5$, and write $N$ for the number of these windows assigned to it, breaking ties arbitrarily. Each assigned position has the form $p^2q$ with $P\le p<2P$; call $p$ a mark and $q$ its cofactor.

If $x\ge P^4 H^{3.1}$, count all quadruples of marks in a window. There are $O(P^4 H^3)$ choices for their primes and the three positive offsets from the smallest position. By the Chinese remainder theorem the smallest position then has at most $1+x/P^8$ possibilities. Each window contributes $\gg s^4$ quadruples and none are repeated across windows. Hence

$$
 N\ll P^4 H^3(1+x/P^8)/s^4\ll (P^4/H+x/(HP^4))(\log H)^4
  \ll xH^{-4.1}(\log H)^4.
$$

Hereafter $x<P^4H^{3.1}$, so

$$
 H^5/(\log H)^5\ll x\le H^{23.1}.
$$

Uniformly in this range, a divisor function of an integer $\le x$ and any fixed power of $\log H$ are $H^{o(1)}$. Write $U\preccurlyeq V$ if $U\ll_\epsilon H^\epsilon V$ for every $\epsilon>0$, thereby suppressing such factors. Our aim for each band is $N\preccurlyeq xH^{-4.1}$, enough for (1) on summing over bands. All finite decimal exponents are exact. Put

$$
 \Delta=H/x,\qquad M=xH/P^4,\qquad V=xH^2/P^6.
$$

### Restrictions from derivative estimates

For $r=5,7$ the Huxley–Sargos bound (Proposition 2 of Chan), applied to $f(u)=n/u^2$ on $[P,2P]$ with $\delta=H/P^2$, gives

$$
 \#\{u\in[P,2P)\cap\mathbb Z:\|n/u^2\|\le\delta\}
 \ll P(x/P^{r+2})^{2/[r(r+1)]}
   +P(H/P^2)^{2/[(r-1)(r-2)]}
   +(HP^{r-1}/x)^{1/(r-1)}+1 .
$$

Indeed $|f^{(j)}|\asymp x/P^{j+2}$ for $j=r-1,r$, and $\delta<1/4$. The norm denotes distance to the nearest integer; every mark of the window starting at $n$ would be counted.

For $P\le H^{1.07}$ take $r=7$. Since $x<P^4H^{3.1}$ the first term is at most $H^{3.1/28}P^{23/28}$, the second is $H^{1/15}P^{13/15}$, and the third is $\ll PH^{-2/3}(\log H)^{5/6}$. All are $o(s)$ since $3.1+23(1.07)<28$ and $1+13(1.07)<15$, so there are no such windows. For $P\le H^{1.10}$ take $r=5$ as in Chan (24). The second and third terms, $H^{1/6}P^{2/3}$ and $P(H/x)^{1/4}$, are $o(s)$, so if $N>0$ then $x^{1/15}P^{8/15}\gg s$. In particular,

$$
 x\gg H^{15}P^{-8}(\log H)^{-15}\quad(P\le H^{1.10},\ N>0). \tag{2}
$$

## 2. Geometry of cofactor vectors

For two or three distinct primes $p_i$ in the band, consider all positive integral vectors $\mathbf q=(q_i)$ with $m_i=p_i^2q_i$ distinct, in $(x/2,x]$, and within $H$ of one another. Each vector identifies at most one window. Write $v_i=P^2/p_i^2$; then

$$
 \mathbf q=(m_1/P^2)\mathbf v+O(H/P^2).
$$

The vectors and the origin lie in a convex tube of length $O(x/P^2)$ and radius $O(H/P^2)$ about the line spanned by $\mathbf v$. According to the dimension of their real linear span:

1. In dimension one, every vector is a positive integral multiple of one primitive vector after choosing its sign. The number of vectors with common divisor at most $D$ is at most $D$. The gcd always divides a nonzero difference of positions of absolute value at most $H$, so even without this restriction there are at most $H$ vectors.
2. In dimension two, the number is $\ll M/A$. For pairs put $A=1$; for triples let $A=|\mathbf a|$ be the Euclidean length of a primitive integral normal to the plane. In the latter case,
   $$
     |\mathbf a\cdot\mathbf v|\ll A\Delta. \tag{3}
   $$
3. In dimension three, the number is $\ll V$.

Indeed in dimension two the section of the tube has area $O(M)$, using in the plane one direction perpendicular to $\mathbf v$ and its orthogonal complement in the plane. Every nondegenerate lattice triangle there has area at least $A/2$, by the cross product in three dimensions or the determinant for pairs. In dimension three the volume is $O(V)$, and each lattice tetrahedron has volume at least $1/6$ if nondegenerate. In either case triangulate the hull using every point as a vertex (insert unused points successively by subdividing the simplex face containing the point in its relative interior and the incident simplices). The number of vertices is at most the number of top-dimensional simplices times the number of vertices per simplex. Finally (3) follows by orthogonality and $m_1>x/2$.

## 3. A local estimate for plane normals

Write $k=P/H$ and $R=H^{2.1}/P$. For triples of primes $p,p+d,p+e$ with $0<d<e\le L$ having dimension two in §2, we will prove

$$
 \sum A^{-j}\preccurlyeq P L^2/R^j \tag{4}
$$

in the following two ranges:

* $j=1$, $H^{1.07}<P\le H^{1.10}$, $L\asymp k\log H$;
* $j=2$, $H^{1.10}\le P\le H^{1.26}$, $L\asymp k^2(\log H)^2$.

The terms with $A\ge R$ already suffice for this bound since there are $O(PL^2)$ possible prime triples. For the others work in a dyadic range $B\le A<2B$, $B\le R$. Introduce the integers

$$
 b=a_1+a_2+a_3,\qquad t=bp-2(a_2d+a_3e).
$$

By (3), writing $C_i(p)=1-(p/(p+i))^2$, we have

$$
 b=a_2 C_d(p)+a_3 C_e(p)+O(B\Delta).
$$

Since $C_i(p)=2i/p+O(i^2/P^2)$, this gives

$$
 |b|\ll BL/P,\qquad |t|\ll BL^2/P, \tag{5}
$$

using $\Delta P^2=o(1)$.

### 3.1. Zero sum of the coefficients

When $b=0$, $|a_2|\asymp B$ because $C_e\asymp e/P$, $0<C_d<C_e$, $\Delta P=o(1)$ and $a_1=-a_2-a_3$. Thus

$$
 \left|\frac{C_d(p)}{C_e(p)}+\frac{a_3}{a_2}\right|\ll\Delta P/e.
$$

The quotient on the left before adding $a_3/a_2$ equals

$$
 \frac d e\frac{2p+d}{2p+e}\frac{(p+e)^2}{(p+d)^2},
$$

whose logarithmic derivative is

$$
 2(e-d)\left(\frac1{(2p+d)(2p+e)}-\frac1{(p+d)(p+e)}\right).
$$

For fixed $d,e$ the rational $-a_3/a_2$ is within $O(L/P)$ of $d/e$, since $\Delta P^2=o(1)$. Each rational permits at most $O(1)$ integers $p$, since the allowed interval has length $O(\Delta P^3/[d(e-d)])=o(1)$ by $x\gg H^5/(\log H)^5$. There are $O(1+B^2 L/P)$ possible rationals by spacing fractions of denominator at most $2B$.

To sum inverse squares we also need $1/A\ll L^2/P$. Indeed if $a_2d+a_3e\ne0$, its absolute value is at least 1, so (5) with $b=0$ gives this. Otherwise $a_3=-a_2d/e$ and

$$
 |a_2 C_d+a_3 C_e|
 =|a_2|d\,|C_d/d-C_e/e|\asymp B d(e-d)/P^2\gg B/P^2,
$$

impossible because this must be $O(B\Delta)$ and $\Delta P^2=o(1)$.

For $b=0$ the total contribution to (4), including all dyadic $B$, is consequently

$$
 \preccurlyeq
 \begin{cases}
 L^2(1+R L/P),&j=1,\\
 L^2(L^4/P^2+L/P),&j=2 .
 \end{cases} \tag{5a}
$$

Indeed for each $d,e$ the count in each dyadic range is $O(1+B^2 L/P)$ and every nonempty range has $B\gg P/L^2$.

### 3.2. Nonzero sum: an approximate congruence

For $b\ne0$ define $C=3be+2t$, $F=2be^2+et$, and $D_0=d(e-d)$. Eliminating $a_3$ between $a_2d+a_3e=(bp-t)/2$ and the equation preceding (5) gives

$$
 2D_0 a_2=(Cp+F)\frac{(p+d)^2}{3p^2+2p(d+e)+de}+O(B\Delta P^2).
$$

Indeed $C_i(p)/i=(2p+i)/(p+i)^2$, so the difference of these ratios for $d,e$ has numerator $(e-d)(3p^2+2p(d+e)+de)$ over denominator $(p+d)^2(p+e)^2$. Write

$$
 U(p)=\frac{(p+d)^2}{3p^2+2p(d+e)+de}
 =\frac13+\frac{4d-2e}{9p}+O(L^2/P^2).
$$

The derivative of the remainder is $O(L^2/P^3)$, by the same Taylor expansion in $1/p$ of this rational function, with $d,e$ fixed. Since $|C|\ll BL^2/P$ and $|F|\ll BL^3/P$, setting

$$
 W(p)=9(Cp+F)U(p)-3Cp-3F-(4d-2e)C,\qquad E_B=1+BL^4/P^2,
$$

gives $|W(p)|\ll E_B$ and $|W'(p)|\ll E_B/P$. The equation is therefore

$$
 18D_0 a_2-3Cp-3F-(4d-2e)C=W(p)+O(B\Delta P^2). \tag{6}
$$

Note that $L^2=o(P)$ and $B\Delta P^2\le R\Delta P^2=o(1)$ in both ranges.

**Case $C\ne0$.** Fix $d,e,b,t$. Divide $[P,2P]$ into $O(E_B)$ intervals of length at most $P/E_B$. On each, $W(p)$ varies by $O(1)$, so (6) leaves only $O(1)$ possible integers on the left. Each such value restricts $p$ modulo $D_0$ to at most $\gcd(3C,D_0)$ residue classes. Hence the number of possible $p$ in all intervals is

$$
 \ll (P/D_0+E_B)\gcd(3C,D_0)
 \le (P/D_0)(1+E_B L^2/P)\gcd(3C,D_0)
$$

up to an absolute constant. For fixed $b,d,e$, as $t$ varies the nonzero $C$ are distinct with $|C|\ll BL^2/P$. For $Y\ge1$,

$$
 \sum_{1\le c\le Y}\gcd(3c,D_0)\le 3Y\tau(D_0)
$$

by summing over divisors. Thus summing over $t$, over the $O(BL/P)$ **nonzero** choices of $b$, and over $d,e$, and dividing by $B^j$, bounds this contribution to (4) by

$$
 \preccurlyeq \frac1{B^j}\frac{BL}P\frac{BL^2}P
       \sum_{0<d<e\le L}\frac{P}{d(e-d)}(1+E_B L^2/P)
 \preccurlyeq B^{2-j}\frac{L^3}P(1+R L^6/P^3).
$$

Here $\sum 1/[d(e-d)]\ll(\log H)^2$. There is no need to count possible normals again at fixed $p,d,e$, as there is only one primitive plane normal up to sign.

**Case $C=0$.** Now $t$ is fixed by $b,e$, and $F=be^2/2$. By (6), $12D_0 a_2=be^2+r$ for some integer $|r|\ll E_B$. For fixed $b,e,r$ with $be^2+r\ne0$, its divisors determine $D_0$ up to $H^{o(1)}$ choices and each $D_0$ permits at most two $d$. For a zero right side one has $e\ll \sqrt{E_B}$ since $b\ne0$, so at most $O(E_B)$ pairs $d,e$ for each $b$. There are therefore $\preccurlyeq LE_B$ pairs $d,e$ per $b$. Counting $p$ trivially and dividing by $B^j$ gives a contribution $\preccurlyeq B^{1-j}L^2 E_B$. In particular when $j=2$ this is $\preccurlyeq (L^3/P)(1+L^3/P)$ because $B\gg P/L$ by (5).

### 3.3. Verification of the exponents

For $j=1$ we have $L\asymp k\log H$ and $E_B\preccurlyeq1$. The sum of (5a) and the two bounds from §3.2, over all dyadic ranges, is $\preccurlyeq L^2(1+R L/P)$. Now $1+RL/P\preccurlyeq 1+H^{0.1}/k\ll H^{0.03}$, whereas $P/R=k^2 H^{-0.1}\ge H^{0.04}$. This proves (4) for $j=1$.

For $j=2$ we have $P/R^2=k^4 H^{-0.2}/P$. The sum of all the bounds is

$$
 \preccurlyeq L^2\left(\frac{L^4}{P^2}+\frac{L}P+\frac{R L^7}{P^4}\right).
$$

Dividing the three terms inside parentheses by $P/R^2$ and using $L\asymp k^2(\log H)^2$, the ratios are bounded up to $H^{o(1)}$ by, respectively,

$$
 P^3 H^{-3.8},\qquad H^{0.2}/k^2,\qquad P^6 H^{-7.7}.
$$

All are bounded since $H^{1.10}\le P\le H^{1.26}$. This proves (4).

### 3.4. The smallest remaining band

If $H^{1.07}<P\le H^{1.10}$, partition the band into $\lfloor s/6\rfloor$ boxes of width $L\asymp k\log H$. Each window contributes $\gg s$ triples of marks in common boxes: the boxes containing at most two account for at most $s/3$ marks, and $\binom{j}{3}\ge j/3$ for $j\ge3$. There are $O(PL^2)$ possible prime triples. Combining §2 and (4) with $j=1$ and dividing by the number of triples per window gives

$$
 N\preccurlyeq\frac{PL^2(H+V+M/R)}s
 \preccurlyeq \frac{P^3}{H^2}+\frac{x}{HP^3}+\frac{x}{H^{4.1}} .
$$

The first term is at most $H^{1.30}$, whereas $x\gg H^{6.2}(\log H)^{-15}$ by (2). The second term suffices since $P\ge H^{1.07}$. We have proved the desired bound here.

## 4. Intermediate primes: $H^{1.10}\le P\le H^{1.80}$

In this section suppose additionally that **either** $P\le H^{1.65}$ **or** $x\ge H^{1.9}P^2$. The remaining case will be covered in §5.

### 4.1. Shared primes

Write $\mathcal P_i$ for the set of marks in window $i$. We may assume $N>xH^{-4.1}$. For ordered pairs of different windows let $t_{ij}=|\mathcal P_i\cap\mathcal P_j|$ and set $T=s^2/(8P)$. By Cauchy–Schwarz on the frequencies of primes,

$$
 \sum_{i\ne j}t_{ij}\ge (Ns)^2/(2P)-NH\ge 3N^2T
$$

for large $H$, as $N\ge H^{0.90-o(1)}$ and $T\ge H^{0.20-o(1)}$. Discard the pairs with $t_{ij}<T$, losing at most $N^2T$.

For each common prime $p$ consider the ratio $r=q_{jp}/q_{ip}$ of its two cofactors. Discard a pair if some one ratio occurs at least $t_{ij}/2$ times. We prove that this costs $o(N^2T)$ in the sum of $t_{ij}$.

**The ratio graph.** For such a dominant ratio choose one label $r_{ij}$, using reciprocal labels $r_{ji}=1/r_{ij}$ in the reverse direction. Let $n_i$ be the left endpoint of window $i$. Then $r_{ij}\in[1/2,2]$ and

$$
 |r_{ij}-n_j/n_i|\ll\Delta .
$$

The reduced denominator divides at least $t_{ij}/2$ distinct positions in window $i$. It follows that the height (maximum of reduced numerator and denominator) is $\ll H/t_{ij}$. For dyadic $B$, form a simple graph on the $N$ windows whose edges are the discarded pairs with label height in $[B,2B)$. We have

$$
 B\ll H/T\ll P(\log H)^2/H,\qquad B^4\Delta=o(1).
$$

For each ordered pair of vertices $i,k$, allowing $i=k$, every two-edge path $i,j,k$ gives a product $r_{ij}r_{jk}$ of height $\le 4B^2$ within $O(\Delta)$ of $n_k/n_i$. By spacing of distinct rationals this product is unique if any path exists. Write it as $a/c$ in lowest terms, of height $L=\max(a,c)$. Factorizations

$$
 (u/v)(w/z)=a/c
$$

arising from the two labels have $uw=a\ell$ and $vz=c\ell$ with $1\le\ell\le4B^2/L$. Each $\ell$ gives only $H^{o(1)}$ possibilities by the divisor bound. For fixed $i$ and first ratio there are $O(1)$ possible $j$, as $n_j$ is in an interval of length $O(H)$ and the windows are disjoint. Thus the number of paths for $i,k$ is $\preccurlyeq B^2/L$.

For fixed $i$, each product $a/c$ also allows only $O(1)$ vertices $k$ by the same spacing of windows. Hence over reachable $k$ the sum of $1/L$ is $O(\sqrt N)$: there are $O(l)$ ratios of height exactly $l$, so sum trivially through $\sqrt N$ and bound each of the remaining at most $N$ terms by $1/\sqrt N$. Consequently the total number of two-edge paths, including backtracks, satisfies

$$
 \sum_j\deg(j)^2\preccurlyeq B^2 N^{3/2},
 \qquad
 \sum_j\deg(j)\preccurlyeq B N^{5/4}.
$$

Each directed edge carries $t_{ij}\ll H/B$, so the total loss over all dyadic graphs is $\preccurlyeq H N^{5/4}=o(N^2T)$; indeed if $P\le H^{1.65}$ then $(P/H)/N^{3/4}\le H^{0.65-0.675+o(1)}$, while for $P>H^{1.65}$ our extra assumption gives $N>P^2 H^{-2.2}$, so $(P/H)/N^{3/4}\le H^{0.65}/\sqrt P\le H^{-0.175}$.

**Independent collisions.** Any ratio occurring at least twice has reduced denominator at most $H$, as it divides a nonzero difference of positions in window $i$. There is at most one such repeated ratio per pair, because any two are within $O(\Delta)$ of $n_j/n_i$ and $\Delta H^2=o(1)$. Thus for every remaining pair we can retain at least $t_{ij}/2$ shared primes on which the ratios are all distinct. Over the remaining pairs the sum of the $t_{ij}$ is $\gg N^2T$.

Every triple among the retained shared primes gives two linearly independent cofactor vectors. For a fixed prime triple and ordered pair of cofactor vectors there is no further multiplicity from windows. Hence over all prime triples we have at least

$$
 \gg N^2 T^3 \tag{7}
$$

ordered collisions of independent cofactor vectors, using $t_{ij}\ge T$. Moreover if we partition the band into $\lfloor T/16\rfloor$ boxes of width $L\asymp k^2(\log H)^2$, we have at least

$$
 \gg N^2 T \tag{7a}
$$

such collisions with all three primes in one box. Indeed per remaining pair, boxes with at most two retained primes account for at most $T/8$ primes, and the others give $\gg t_{ij}$ triples.

For $H^{1.10}\le P\le H^{1.26}$ apply the local count (7a). By §2 and (4) with $j=2$ the independent collisions can arise only in dimensions two or three, and so

$$
 N^2 T \preccurlyeq PL^2(M^2/R^2+V^2)
 \preccurlyeq \frac{x^2}{P H^{6.2}}+\frac{x^2}{P^7}
 \ll \frac{x^2}{P H^{6.2}}.
$$

Here the last comparison uses $P^6\ge H^{6.60}$. As $T=s^2/(8P)$, we get $N\preccurlyeq x H^{-4.1}$ as required.

### 4.2. A weighted bound for planes

Suppose now that $H^{1.26}\le P\le H^{1.80}$. Over all prime triples in the band that have dimension two in §2 we claim

$$
 \sum \frac1{A^2}\preccurlyeq \frac{P^5}{H^{4.2}}. \tag{8}
$$

Put $R=H^{2.1}/P$. For $A\ge R$ use the trivial $O(P^3/R^2)$. For $A<R$ consider a dyadic range $B\le A<2B$. Reorder the coordinates so $|a_1|\ge |a_2|\ge |a_3|$. By (3), $|a_1|\asymp |a_2|\asymp B$ since the entries of $\mathbf v$ are between $1/4$ and 1. If $a_3=0$, then

$$
 |a_1p_2^2+a_2p_1^2|\ll R\Delta P^2=H^{3.1} P/x=o(1).
$$

The resulting exact equality forces $p_1^2\mid a_1$, impossible as $0<|a_1|<R<P^2$. Thus write $m=|a_3|\ge1$.

For each fixed normal the number of prime triples satisfying (3) is

$$
 \ll P+P^{5/2}\sqrt{\Delta B/m}. \tag{9}
$$

To prove this, set $t=p_1/p_3$ and $y=p_2/p_3$, both in $[1/2,2]$. Condition (3) gives $|y-f(t)|\ll\Delta$ with

$$
 f(t)=t(c+b t^2)^{-1/2},\qquad c=-a_1/a_2,\qquad b=-a_3/a_2.
$$

Indeed $y^{-2}=c/t^2+b+O(\Delta)$, so we may restrict to the interval in $[1/2,2]$ where $1/8\le c/t^2+b\le 8$. On it $|f'|\asymp1$ and $|f''|\asymp m/B$ with constant sign, since

$$
 f'=c(c+b t^2)^{-3/2},\qquad f''=-3cbt(c+b t^2)^{-5/2}.
$$

Partition this interval into $O(P)$ intervals of length at most $\kappa/P$ for a small absolute $\kappa>0$. All points in any one are collinear: for any three, the determinant of their rows $(t,y,1)$ is $O(\kappa^3/P^3+\kappa\Delta/P)$ by subtracting a tangent line. This is less than $1/(8P^3)$ for small enough $\kappa$ and large $H$, because $\Delta P^2=o(1)$; any nonzero determinant has size at least $1/(8P^3)$. The points have distinct $t$ coordinates, since the reduced fraction $p_1/p_3$ determines $p_1,p_3$, and the allowed $y$-interval is shorter than $1/p_3$.

Singleton intervals cost $O(P)$ points. The other intervals give at most $O(P)$ distinct lines, each having a primitive integer equation of coefficient length $Q$ (Euclidean norm). For any one such line $y=\ell(t)$, the set $|f(t)-\ell(t)|\ll\Delta$ lies in at most two intervals of length $O(\sqrt{\Delta B/m})$. Indeed on each side of a possible zero of $f'-\ell'$ the derivative has constant sign and changes at rate at least a constant times $m/B$ in absolute value, so the change in function value over length $w$ is $\gg w^2 m/B$. The corresponding points have Euclidean diameter $O(\sqrt{\Delta B/m})$ per interval by the bound on $f'$. Any two distinct rational points from the triples on this line are separated by $\gg Q/P^2$: the cross product of their integer lifts $(p_1,p_2,p_3)$ is a nonzero integral multiple of the primitive equation vector, and its length is at most a constant times $P^2$ times their distance in the bounded chart. Thus the line contributes $\ll 1+P^2\sqrt{\Delta B/m}/Q$ points. We have the improved line count

$$
 \sum_{\text{distinct lines}}1/Q\ll P^{1/2}.
$$

Indeed each line comes from two points in one interval of length $\kappa/P$. By their separation $\gg Q/P^2$ and the bound on $f'$, their horizontal distance is also $\gg Q/P^2$ since $\Delta P^2=o(1)$. Their slope $s_0$ is bounded and differs from some $f'(\tau)$ in this interval by $O(\Delta P^2/Q)$, by the secant mean value theorem. Write the primitive line equation $a t+b' y+c'=0$. At fixed $a,b'$ with $\max(|a|,|b'|)\le Y\le P^{1/2}$, we have $Q\asymp |b'|$, since the slope $s_0=-a/b'$ and the intercept are bounded. The intercept $-c'/b'$ is within $O(1/P+\Delta)$ of $f(\tau)-s_0\tau$. All possible $\tau$ for that fixed $a,b'$ satisfy $|f'(\tau)-s_0|\ll\Delta P^2/|b'|$. Since $f'$ is monotone this estimate holds between any two such $\tau$, so the oscillation of $f(\tau)-s_0\tau$ is $O(\Delta P^2/|b'|)$. Multiplying the combined errors by $|b'|$ gives $O(1)$; hence there are only $O(1)$ possible integers $c'$ for those $a,b'$. Thus $O(Y^2)$ lines have $Q\le Y$ for $Y\le P^{1/2}$. Dyadic summation up to $P^{1/2}$, and the trivial $O(P)$ line count thereafter, give the assertion. This proves (9).

There are $O(B^2)$ possible normals at each fixed $m\le2B$, and $\sum_{m\le2B}\sqrt{B/m}\ll B$. Dividing the sum of (9) by $B^2$ and summing dyadic ranges yields

$$
 \sum_{A<R}1/A^2\ll R(P+P^{5/2}\sqrt\Delta)
 \ll H^{2.1}+H^{0.1}P^{3/2}(\log H)^{5/2}
 \preccurlyeq P^5/H^{4.2}
$$

since $P\ge H^{1.26}$, $5(1.26)=6.3$ and $(7/2)(1.26)>4.3$. This proves (8).

### 4.3. Completing the collision count

The independent pairs in (7) arise only in dimensions two or three. Their number by §2 and (8) is

$$
 \preccurlyeq M^2 P^5/H^{4.2}+P^3 V^2
 \ll \frac{x^2}{H^{2.2}P^3}
$$

since $P\ge H^{1.26}$. Comparing with (7), using $T\asymp H^2/(P\log^2 H)$, gives $N\preccurlyeq x/H^{4.1}$ as required.

## 5. Large primes and the remaining intermediate band

Here $P\ge H^{1.65}$, and we assume **either** $P\ge H^{1.80}$ **or** $x\le H^{1.9}P^2$.

First suppose $x\ge H^{2.1}P^2$. For any fixed $\xi>0$, each window contains $\gg s^2$ pairs of marks with cofactor gcd at most $H^\xi$, since for each cofactor $q$ the number of bad partners is at most $2H^{1-\xi}\tau(q)=o(s)$. Indeed a common divisor $d$ divides the nonzero difference of positions, and there are at most $2H/d$ positions divisible by any $d\le H$. For each fixed prime pair §2 gives $\ll M+H^\xi$ cofactor pairs. Consequently

$$
 N\ll P^2(M+H^\xi)/s^2
 \ll (\log H)^2\left(\frac{x}{HP^2}+H^\xi\frac{P^2}{H^2}\right)
 \ll (\log H)^2 xH^{-4.1+\xi}.
$$

This suffices since $\xi>0$ is arbitrary. Now suppose $x<H^{2.1}P^2$. Partition the band into $\lfloor s/6\rfloor$ boxes of width $L\asymp P\log H/H=o(P)$. For a pair of marks $p,p+d$ in a box let $a,a-e$ be their two cofactors in that order. Then $0<d\le L$ and

$$
 |d(2p+d)a-e(p+d)^2|\le H.
$$

Here $1\le e\ll d x/P^3$: indeed $a\asymp x/P^2$, and $x/P\ge\sqrt x\gg H$ since a nonempty band of marks requires $P\le\sqrt x$. With the integer

$$
 t=4da-e(2p+3d),
$$

multiplication by 4 and rearrangement give

$$
 |(2p+d)t-ed^2|\le 4H. \tag{10}
$$

Thus $t\ge0$. If $t=0$, then $d\mid 2ep$ and hence $d\mid 2e$ since $p$ is prime and $d<p$. For fixed $p,a$ the expression

$$
 2e/d=8a/(2p+3d)
$$

would be integral, but its right side is strictly decreasing with variation $\ll xL/P^4\ll H^{1.1}\log H/P=o(1)$ over $1\le d\le L$, using $x<H^{2.1}P^2$. Hence at most one such partner exists for each first mark. In every box containing $j\ge3$ marks, at least $\binom j2-(j-1)\ge j/3$ pairs have $t>0$. The boxes with fewer marks account for at most $s/3$ marks, so each window supplies $\gg s$ positive-$t$ pairs.

For fixed $d,e$ write $g=\gcd(d,e)$. Put

$$
 T=ed^2/P,\qquad m=\gcd(2e,4d),\qquad D=4d/m .
$$

Positive $t$ satisfy $t\asymp T$ by (10), as $H=o(P)$. Each $t$ is a multiple of $g$, and $g\le m\le 4g$, so if there are any, then $T\gg m$. Also

$$
 2e p\equiv -3ed-t\pmod{4d}.
$$

For solubility, $t$ must be in one residue class modulo $m$, say $t=t_0+mj$ with integer $j$. Dividing the congruence by $m$ and inverting $2e/m$ modulo $D$ gives $p\equiv u_0+u_1 j\bmod D$ for fixed integers $u_0,u_1$ (the class is trivial if $D=1$). Thus (10) implies that

$$
 F(j)=\frac{ed^2}{2D(t_0+mj)}-\frac{d}{2D}-\frac{u_0+u_1j}{D}
$$

is within $O(W)$ of an integer $z=(p-u_0-u_1j)/D$, where

$$
 W=\frac{H}{TD},\qquad
 |F''|\asymp\lambda=\frac{ed^2m^2}{D T^3}
                  =\frac{P m^2}{D T^2}.
$$

Each $(j,z)$ determines $p,t$ and thus $a$ and the window. Their count is trivially $\ll (T/m)(1+W)\ll T+H/d$ by the interval length and $T\gg m$. If $x\le H^{1.9}P^2$ this already suffices: writing $Q=x/P^2$, summing over $d\le L$, $1\le e\ll dQ/P$ gives

$$
 Ns\ll \frac{Q^2 L^5}{P^3}+\frac{Q H L}P
 \preccurlyeq \frac{x^2}{P^2 H^5}+\frac{x}{P^2}.
$$

Division by $s$ gives $N\preccurlyeq x H^{-4.1}$ since $x\le H^{1.9}P^2$ and $P\ge H^{1.65}$.

### 5.1. The final transition

It remains to consider $P\ge H^{1.80}$ and $H^{1.9}P^2<x<H^{2.1}P^2$. For fixed $d,e$ we bound the number of $(j,z)$ by

$$
 \ll \left(1+(ed)^{1/3}+H/d\right)
     \left(1+\sqrt{W/\lambda}\right). \tag{11}
$$

If $W$ is greater than a small fixed constant, summing $O(W)$ possibilities over $O(T/m)$ integers $j$ gives $O(H/d)$ at once. Otherwise each $j$ has at most one $z$ by taking that fixed constant small enough. On any interval of length $\kappa\min(\lambda^{-1/3},W^{-1})$, with $\kappa>0$ small enough, all the integer points $(j,z)$ in the strip are collinear. Their determinant of three rows $(j,z,1)$ is $O(\kappa^3+\kappa)$ by subtracting a tangent, hence less than 1 in absolute value. Since $|F''|\asymp\lambda$, the line can stay within the strip only on at most two subintervals of length $O(\sqrt{W/\lambda})$, by the same curvature argument as in §4.2. The whole parameter interval has length $O(T/m)$, so the count is

$$
 \ll \big(1+(T/m)(\lambda^{1/3}+W)\big)(1+\sqrt{W/\lambda}).
$$

This proves (11), since $(T/m)\lambda^{1/3}=(ed/4)^{1/3}$ and $(T/m)W=H/(4d)$.

Finally write $Q=x/P^2<H^{2.1}$ and recall $k=P/H\ge H^{0.80}$. Since $d\ll k\log H$ and $1\le e\ll dQ/P$, we have

$$
 W/\lambda=T/(k m^2)\ll (Q/H^2)(\log H)^3\preccurlyeq H^{0.1}.
$$

The sum of $1+(ed)^{1/3}$ over $d,e$ is $\preccurlyeq(kQ/H)^{4/3}$, by $e\ll (Q/H)\log H$ and $ed\ge1$. The sum of $H/d$ over the same ranges is $\preccurlyeq Q$ by using $e\ll dQ/P$. Dividing the sum of (11) by $s$ yields

$$
 N\preccurlyeq H^{-1+0.05}
     \left((kQ/H)^{4/3}+Q\right)
 \ll Qk^2 H^{-2.1}=xH^{-4.1}.
$$

Indeed the ratio of the first term to $Qk^2 H^{-2.1}$ is
$H^{1.15-4/3}Q^{1/3}k^{-2/3}\le H^{-1/60}$, and the ratio of the second is $H^{1.15}/k^2\le H^{-0.45}$. Summing the band estimates and including the original large-square exception proves (1).

## 6. Passing to the limit

For fixed $h$ the density $d_h$ exists: replace squarefreeness throughout $[n,n+h]$ by avoidance of $p^2$ for $p\le y$. The resulting event is periodic, and the upper density of discrepancies is at most $(h+1)\sum_{p>y}p^{-2}$ by counting multiples up to $X+h$ and then taking $X\to\infty$. Also $d_1\ge 1-2\sum_p p^{-2}>0$.

Partition $(0,X]$ into dyadic intervals $(x/2,x]$ with $x=X/2^j$. The gaps crossing their boundaries, including the last gap over $X$, contribute $O_\alpha(1+X^{\alpha/5}(\log(2X))^{\alpha+1})=o(X)$ by the squarefree gap bound, since only $O(\log(2X))$ boundaries above 1 occur and at most one gap crosses each. For all other gaps, choosing $0<\epsilon<4.1-\alpha$, by (1) and $\sum_j X/2^j=2X$ their normalized contribution from lengths greater than a large dyadic $Y$ is

$$
 \ll_{\alpha,\epsilon}\sum_{\substack{H\ge Y\\ H\ {\rm dyadic}}}
 H^{\alpha-4.1+\epsilon}=o_{Y\to\infty}(1).
$$

Taking $X\to\infty$ at fixed $Y$, then $Y\to\infty$, proves convergence of the series and the claimed formula. The same limit holds with the convention $s_{i+1}\le X$.
