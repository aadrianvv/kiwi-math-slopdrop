# The sharp quadratic envelope for disjoint covering systems with one repeated modulus

**Research draft, 12 December 2026.** This addresses the extremal problem in [Yu Hashimoto, arXiv:2603.26043v2, Problem 4.1 and Conjecture 4.2](https://arxiv.org/abs/2603.26043v2). Hashimoto proves finiteness for fixed multiplicity. We determine the sharp asymptotic upper envelope and show that every near-extremizer uses only the primes 2 and 3. The exact maximum at each multiplicity remains open here.

## Theorem

Suppose a partition of the integers into residue classes has smallest modulus at least three. All moduli are distinct except the largest, $n$, occurring $m\ge2$ times. Then

$$
n\le (m+1)^2/2.
$$

Moreover, if $n$ has a prime divisor at least five, then
$$
n\le \frac{15}{32}(m+1)^2.
$$
Over these normalized partitions, $\limsup_{m\to\infty} n/m^2=1/2$. Here the limsup allows the multiplicity to vary through a sequence of examples.

More generally, a disjoint family of residue classes with pairwise distinct moduli dividing $n$, all moduli at least three, leaves at least $\sqrt{2n}-2$ points uncovered, with the corresponding improvement when $n$ has a large prime divisor. The proof even permits an empty family. In the original partition every modulus divides $n$, by the standard maximal-modulus lemma recalled in Hashimoto's introduction. Indeed, any divisibility-maximal modulus appearing just once contradicts the character sum over the partition at a primitive character of that order.

## 1. Adding a prime

For a set $U\subseteq\mathbb Z/N$, let $S(U)$ be the sum of the **distinct sizes** of cosets of subgroups contained in $U$. Then
$$
S(U)\le |U|\prod_{p\mid N}\frac p{p-1}. \tag{1}
$$

To see this, use CRT coordinates, one for each prime power, ordering the elements of each coordinate by their base-$p$ digits starting with the least significant digit. A coset is a product of intervals with side lengths powers of the respective primes. Compress the set in one coordinate by replacing every line section with the initial segment of the same size. Every box present before compression gives a box of the same shape afterwards, since over its entire base the line sections are long enough. Compressing in all coordinates therefore leaves, for each size $s=\prod p^{i_p}$ counted by $S$, the box with side lengths $p^{i_p}$ anchored at the origin. Use zero-based indices. In each such box retain just the product of the intervals $[p^{i_p-1},p^{i_p})$ for $i_p>0$, using $\{0\}$ for $i_p=0$. These products are disjoint and each has size at least $s\prod_{p\mid N}(1-1/p)$. This proves (1).

Suppose the uncovered set after the moduli dividing $N$ have been used is $U$. On passing to $NT$, where $T=P^e$ for a new prime $P$, there are initially $T|U|$ free points. A new coset has projection onto $\mathbb Z/N$ contained in $U$ by disjointness. For each new prime exponent $1\le i\le e$ in its modulus, its size is $sT/P^i$ and each $s$ occurs at most once at that exponent. Thus the new number of holes is at least
$$
T|U|-\frac{T-1}{P-1}S(U)\ge
L_P(T)|U|,\quad L_P(T)=T-\frac{T-1}{P-1}\prod_{p\mid N}\frac p{p-1}. \tag{2}
$$

## 2. Starting with two primes

Write $n=ABR$ with $A=2^a,B=3^b$ and $\gcd(R,6)=1$. First suppose $AB>1$. In $\mathbb Z/(AB)$ all the moduli used have a common factor 2 or a common factor 3, since a pure power of 2 and a pure power of 3 cannot be disjoint. Use either applicable case, choosing a prime present in $AB$. If there are no moduli, choose any prime present.

* In the common-2 case the available sizes are $2^i3^j$ with $0\le i<a,0\le j\le b$, except $AB/2$. Summing gives at least $(A+3B-1)/2$ holes.
* In the common-3 case the available sizes are $2^i3^j$ with $0\le i\le a,0\le j<b$. Let $D$ be the sum of all unused available sizes. The number of holes is
$$
H=A+(B-1)/2+D. \tag{3}
$$

In particular both bounds are at least $\sqrt{2AB}-1/2$. For $R=1$ the result follows, including the trivial $n=1$ case. The only difficult extra prime is 5.

## 3. Widths of holes in the common-3 case

For $U$ the holes in (3) we claim a second bound
$$
S(U)\le 2A+3B/2+6D. \tag{4}
$$
Call the dyadic coordinate width and the ternary coordinate height. At level $j=1,\ldots,b$ we can use at most one rectangle of each width $1,2,\ldots,A$ (powers of two), all of height $V_j=B/3^j$. Write $D_j$ for the sum of the unused widths at that level, so $D=\sum_j V_j D_j$.

Let $k$ be the last level at which a rectangle of width $A$ occurs, or zero if none occurs. First take $k\ge1$. Fix this rectangle. At every level $0\le j<k$ its ancestor strip of height $V_j$ and width $A$ is completely free after placing all rectangles of levels up to $j$. Indeed any such rectangle meeting the strip would meet the chosen full-width rectangle by nesting of ternary intervals.

Let $u_j$ be the maximum free dyadic width across an entire height-$V_j$ strip other than this reserved strip after those placements, or zero if none exists. Put $u_0=0$. At each $1\le j<k$, every rectangle of width greater than $u_{j-1}$ must go into one of the two nonreserved children of the previously reserved strip. Their combined width capacity is $2A$. For $u_{j-1}>0$ the available widths above $u_{j-1}$ sum to $2A-2u_{j-1}$, and for $u_{j-1}=0$ they sum to $2A-1$. At most $D_j$ of this total is missing. In the other strips the previous bound $u_{j-1}$ still applies because the earlier placements are constant across each parent strip. Hence
$$
u_j\le\max(1,2u_{j-1})+D_j\le 2^{j-1}+\sum_{s=1}^j 2^{j-s}D_s,
$$
where the last inequality follows by induction. No final hole of full height $V_j$ can lie in the reserved strip because the chosen rectangle crosses its entire width. For $j=0$ there is consequently no hole of height $B$. For $1\le j<k$ the total widths contributing to $S(U)$ at height $V_j$ are at most $2u_j-1$ if $u_j>0$, and zero otherwise. The total contribution from these levels is therefore bounded by
$$
\sum_{j=1}^{k-1}V_j\left(2^j-1+2\sum_{s=1}^j2^{j-s}D_s\right)
\le 3B/2+6\sum_{s<k}V_sD_s.
$$

For levels $k$ through $b$ use all widths, giving at most $(2A-1)(3V_k-1)/2\le 2A+3A(V_k-1)$. The missing full widths at levels strictly after $k$ cost at least $A(V_k-1)/2$ in $D$. This proves (4), including $k=0$ by applying just this last estimate with $V_0=B$.

## 4. Constants and conclusion

For $R=5$ in the common-3 case, (1) and (4) yield two lower bounds for the final hole count $h$:
$$
h\ge 5H-3H=2A+B-1+2D,\qquad
h\ge 5H-(2A+3B/2+6D)=3A+B-5/2-D.
$$
Taking weights $1/3,2/3$ gives $h\ge 8A/3+B-2\ge\sqrt{32n/15}-2$. In the common-2 case (2) alone gives $h\ge A+3B-1\ge\sqrt{12n/5}-1$.

For completeness we check all remaining factors. Introduce the prime powers in increasing order and divide (2) by $\sqrt T$. Each multiplier $L_P(T)/\sqrt T$ is increasing for $T\ge P$ by the formula $L_P(T)=(1-c)T+c$ with $c=\prod_{p\mid N}(p/(p-1))/(P-1)\le3/4$. For $P\ge11$, the preceding product is at most $7(P-1)/16$. This holds at 11 since $2\cdot(3/2)\cdot(5/4)\cdot(7/6)=35/8$, and the step to the next prime follows on multiplying by $P/(P-1)$. Thus each such multiplier is at least $(9P+7)/(16\sqrt P)>1.9$.

When $AB>1$ the initial ratio $H/\sqrt{AB}$ (using $H$ here for the holes in either case) is at least $2/\sqrt3$. For $AB\ge 6$ this follows from $\sqrt2-1/(2\sqrt{AB})$, and $AB=2,3,4$ follow directly. At 5 the multiplier is at least $2/\sqrt5$, rising to at least $7/5$ for $T\ge25$. At 7 it is at least $(7-15/4)/\sqrt7>1.22$, rising to at least $19/7$ for $T\ge49$ and at least $4/\sqrt7$ if 5 is absent. Multiplying these estimates proves $h/\sqrt n\ge\sqrt{32/15}$ except for the already treated $R=5$ and the case $R=35$. If $AB=1$, the initial ratio is 1, but the first prime gives at least $(P-1)/\sqrt P\ge4/\sqrt5$ and all subsequent multipliers exceed one.

For $R=35$ we have $h\ge(13/2)H$. Thus when $AB\ge6$,
$$
\frac{h+2}{\sqrt n}\ge\frac{13}{2\sqrt{35}}\left(\sqrt2-\frac{5}{26\sqrt6}\right)>\sqrt{32/15}.
$$
For $AB=2,3,4$ at most one small prime is present, so the first multiplier at 5 is at least $3/\sqrt5$, which suffices. This completes the hole bounds. To apply them to the partition, keep one of the $m$ classes of modulus $n$, giving $h=m-1$.

## 5. Sharpness

At each successive ternary split leave one of the three children for recursion. In a second child take the entire strip as one class. In the third take one rectangle of each width $A/2,A/4,\ldots,1$ by successive dyadic bisections. This uses all the common-3 sizes exactly once and has $D=0$. Fill the remaining $A+(B-1)/2$ holes by singletons. Since one singleton was already used, $m=A+(B+1)/2$. Choose $A=2^a,B=3^b$ tending to infinity with $B/A\to2$, possible by irrationality of $\log_3 2$ and density of irrational rotations. This gives $n/m^2\to1/2$.

Consequently any sequence approaching the sharp constant eventually has no prime divisor above three. The common-2 estimate excludes that case as well. In the common-3 case the arithmetic-geometric mean inequality in (3) then forces $B/A\to 2$ and $D=o(m)$.
