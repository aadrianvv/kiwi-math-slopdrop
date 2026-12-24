# Exact binary denominators and the smallest uniform hypergraphs of positive discrepancy

> **Verification campaign (2026-12):** VERIFIED — [report](../../../review/reports/r282.md). This is an internal review of a proposed proof, not a formal verification or external peer review.

All logarithms are to base two. Write
$$
H(r)=\tfrac12 r\log r-r,\qquad
\rho(m)\ \text{for the unique real }r\ge4\text{ with }H(r)=\log m.
$$
For an invertible binary matrix $A$ put $x=A^{-1}\mathbf1$ and let $N(A)$ be the least positive integer $m$ such that $mx$ is integral. Write $t(m)$ for the minimum order of such a matrix with $x\ge0$ and $N(A)=m$.

For an even positive integer $n$, put $s=\operatorname{snd}(n/2)$, the smallest positive integer not dividing $n/2$. Let $f(n)$ denote the fewest edges of an $n$-uniform hypergraph with no red-blue vertex coloring making each edge half red and half blue.

**Theorem.** With absolute implied constants,
$$
\begin{aligned}
\rho(m)-O(1)&\le t(m)\le \rho(m)+O(\rho(m)^{0.69}\log \rho(m)),\\
\rho(s)-O(1)&\le f(n)\le \rho(s)+O(\rho(s)^{0.69}\log \rho(s)).
\end{aligned} \tag{1}
$$
The first estimate is for all sufficiently large $m$, the second for even $n$ with $s$ sufficiently large. The first upper bound holds even requiring $|\det A|=m$, $x>0$, and one coordinate $1/m$.

In particular both growing arguments have leading constant $2$ multiplying $\log m/\log\log m$ or $\log s/\log\log s$ respectively. The estimates retain the linear correction: for $(q,k)=(m,t(m))$ or $(s,f(n))$,
$$
\log q=\tfrac12 k\log k-k+O(k^{0.69}\log^2 k).
$$

## Relation to earlier work

Alon, Kleitman, Pomerance, Saks and Seymour (AKPSS) [1] answered the unboundedness question of Erdős and Sós. Their Theorem 1.3 put $f(n)$ between constant multiples of $\log s/\log\log s$ and $(\log s)^3/\log\log s$. The [first question of §5](https://math.dartmouth.edu/~carlp/alonetal.pdf#page=9) asks to close this gap. Already their Theorems 1.5–1.6, including the bound attributed there to Huckemann, Jurkat and Shapley, give the leading **lower** constant $2$ by inversion of $(k+1)^{(k+1)/2}$. AKPSS also introduced a version of $t$ allowing rectangular matrices with a unique nonnegative solution. Alon and Vũ [2, §4] obtained the leading upper bound on $t$ for infinitely many arguments and asked whether even $O(\log m)$ holds for every $m$.

Cherkashin and Petrov [3, Theorem 1.2] proved $f(n)=O(\log\operatorname{snd}(n))$ and in §4 proposed the matching order of magnitude via matrices of prescribed determinant. For even $n$, $s\le\operatorname{snd}(n)\le 2s$ (since $2s\nmid n$), so (1) gives that order and a sharp asymptotic. No assertion about exact dependence of $f(n)$ on $s$ or monotonicity is made.

The main gain is the uniform upper bound in each case. The construction uses the power-producing binary systems of [4], not just their determinant range. It controls the total negative mass to prescribe the denominator, then uses a second kind of remainder column to avoid the possible loss in [1, Lemma 4.2] from replacing $s$ by an integer as large as $s^2$. Section 4 proves the lower estimate directly. An alternative derivation of that estimate, but not of the upper bound, is to combine [1, Theorem 1.5] with the [Graver determinant bound, (7)](../../../self-posed/r265-graver-determinant-bound/PROOF.md): an irreducible uniform hypergraph on $k$ edges, after removing isolated vertices and dualizing, is an indecomposable regular multihypergraph on $k$ vertices. Thus its uniformity has logarithm at most $H(k)+O(\log k)$.

## 1. Two elementary denominator facts

First, a binary square matrix of order $k$ has absolute determinant at most
$$
\Delta(k)=2^{-k}(k+1)^{(k+1)/2}=2^{H(k)+O(\log k)}. \tag{2}
$$
This is Hadamard's inequality after bordering with ones and converting to signs. If a binary matrix with $k$ rows has a unique nonnegative solution of $Ax=\mathbf1$, its columns on the positive support of $x$ are independent: otherwise one could perturb slightly in either direction there. Choosing an invertible minor on that support and using Cramer's rule gives $N(A)\le\Delta(k)$ (pad the minor with an identity). Conversely one can drop the zero coordinates and use the same square minor to realize that denominator. Thus the two conventions for $t$ agree, and (2) proves the lower bound in (1), since $H'(r)=\tfrac12\log r+O(1)$ for large $r$.

Second, suppose $U$ is a binary square matrix with determinant one whose first row is the unit vector at input coordinate $w$. Set
$$
c=U^{-1}e_1,\qquad M=\sum_{i:c_i<0}|c_i| .
$$
Thus $c_w=1$ and $c$ is integral. In $U$ replace the first row by zero and then complement **every entry of each column** $i$ with $c_i<0$. Call the result $A$. Its first row is the indicator $\eta$ of the negative coordinates. Each other row is $\eta$ plus the corresponding original row multiplied on the right by the diagonal matrix of signs of $c$ (take sign $+1$ at zero). Therefore $A|c|=M\mathbf1$, where absolute values are entrywise. Subtract the first row from the others and undo the column signs. This recovers $U$ with first row replaced by $-\eta$. By the cofactor formula the new determinant is $-\eta c=M$, so $|\det A|=M$. When $M>0$ the denominator is exactly $M$ by coordinate $w$.

Two private variables $a,b$ equal to $-w$ can be secured before this operation with the two rows $a+w=b+w=0$. Do not use $a,b$ in any other equation. Then the columns $A_a,A_b$ have no simultaneous zero, and hence
$$
y=A_a+A_b-\mathbf1\in\{0,1\}^{\operatorname{ord}(A)},\qquad
A^{-1}y=e_a+e_b-x. \tag{3}
$$

## 2. Setting the mass

### 2.1. Input system

Use [4, §§1, 2 and 4] with parameter $h=\lfloor\rho(m)\rfloor$ and **omit** padding and digit readout. For clarity we specify the exact properties used. The order $r$ of the initial system, even with $O(T)$ extra signed copies including the two private variables, satisfies
$$
h-O(h^{0.69})\le r\le h-\tfrac12 h^{0.69}.
$$
It is binary, has determinant one and first row the unit vector at $w$. Among its solution coordinates for right-hand side $e_1$ are
$$
1,z,\ldots,z^T,\qquad B=|z|\ge 2,\qquad
\log B=O(h^{1/3}\log h),\qquad
\log Z=H(h)+O(h^{0.69}\log h),\quad Z=B^T. \tag{4}
$$
Here $T=p+1\asymp h^{2/3}$ and the Walsh block size $S\asymp h^{1/3}$ is a power of four. Indeed [4] chooses $ST$ between $h-O(h^{0.69})$ and $h-h^{0.69}$ using the prime gap theorem of Baker, Harman and Pintz [5], and uses $O(T\log h)=o(h^{0.69})$ extra coordinates. We reserve two positive copies of each $B^j$, $0\le j\le T$, by negations, separate from $a,b$.

The original solution may be taken to have **no zero coordinate**. We give details for this extra property. In the notation of [4, (4)], $D=\sqrt S/2\ge2$ is an integer, $D^2\mid z$, $Y_1/S=(1,z,\ldots,z^{T-1})^\top$, and each successive mode is obtained by multiplying by $D$ times a signed Paley conference matrix $C$ (the sign can change at each step). A main entry is a signed sum of the $Y_{\ell,j}/S$ over nonconstant modes by Walsh inversion. For $j=1$ this sum is $\pm1\bmod D$. For $j\ne1$, the first mode vanishes modulo $D^2$, the second contributes $\pm D\bmod D^2$ because $C_{j1}=\pm1$, and every subsequent mode vanishes modulo $D^2$. The helper defining each nonzero power is a nonzero integer multiple of an initial subset sum. Doubling, addition of positive multiples of that same sum, and negations use no zero coordinates. No zero padding is included.

Let $M_0$ be the initial negative mass. By (2) and the unit determinant, every solution coordinate has magnitude at most $\Delta(r-1)$ by Cramer's rule. In particular
$$
0<M_0\le r\Delta(r-1)<m,\qquad Z<m,
$$
using $r\le h-\tfrac12 h^{0.69}$ and $H(h)\le\log m$. The slack allows corrections without having to predict any sign distribution in the large block.

### 2.2. A readout charging all intermediate negatives

Write
$$
m-M_0=\sum_{j=0}^{T} d_j B^j,\qquad
0\le d_j<B\ (j<T),\qquad 0\le d_T\le m/Z.
$$
The last digit is allowed to be larger. By (4) and $\rho(m)-h<1$ all digits have bit length at most $O(h^{0.69}\log h)$.

For every $\ell\ge1$ the weights $2^i-1$, $1\le i\le\ell$, with coefficients $0,1,2$ give all integers from $0$ through $2\sum_{i=1}^{\ell}(2^i-1)$. Indeed the first weight is one and each next weight is at most one plus twice the sum of its predecessors, so the three translated integer intervals meet or are consecutive. Thus write
$$
d_j=\sum_{i=1}^{\ell} b_{ij}(2^i-1),\qquad b_{ij}\in\{0,1,2\}
$$
with a common $\ell=O(h^{0.69}\log h)$; omit leading all-zero levels.

Process $i=\ell,\ldots,1$ in descending order. Start with a conceptual accumulator $v_{\ell+1}=0$. At step $i$ define one new **negative** coordinate of value $-v_i$ where
$$
v_i=2v_{i+1}+\sum_{j=0}^{T} b_{ij} B^j.
$$
Use one binary equation with the new variable plus two existing positive copies of $v_{i+1}$ (omit them at the first step) and the prescribed numbers of positive copies of the $B^j$. Define two fresh positive copies of $v_i$ by two separate negations of the new negative variable. This uses exactly three rows per level, not per digit per level. All new coordinates are nonzero since the leading level has positive contribution, and every new row has unit pivot. The total additional negative mass is
$$
\sum_{i=1}^{\ell}v_i
=\sum_{j=0}^T B^j\sum_{i=1}^{\ell} b_{ij}(2^i-1)
=m-M_0.
$$
This is why ordinary binary digits alone would not have sufficed for this readout.

Applying §1 now gives $A$ with $|\det A|=m$, positive solution $x=|c|/m$, $x_w=x_a=x_b=1/m$ and the binary column (3). Its order is at most $h+O(h^{0.69}\log h)$. This proves the first assertion.

## 3. Uniform hypergraphs: two remainders

Take this matrix $A$ for $m=s$ and write $q=\lfloor n/s\rfloor$. We describe an incidence matrix, with rows as edges and repeated columns as distinct vertices of the same type. A group of columns $A_i$ with multiplicities $u_i$ contributes $Au$ to the edge sizes. We will also use $l$ copies of one binary filler $y$.

* When $q$ is odd, set $l=n-qs$, $y=\mathbf1$, and $u=qsx$. This is the construction of [1, Theorem 4.1].
* When $q$ is even, set $l=(q+1)s-n$, take $y$ from (3), and set $u=(q+1)sx-l(e_a+e_b)$.

In the second case $0<l<s$, since $s\nmid n/2$ rules out $n=qs$ with $q$ even. In the first case $0\le l<s$. All the $u_i$ are positive integers for large $s$, since in the second case the two reduced multiplicities are $q+1-l$ and $n$ is much larger than $s^2$. Indeed $\operatorname{lcm}(1,\ldots,s-1)\mid n/2$, and the lcm is at least $2^{s-1}/s$: all binomial coefficients in row $s-1$ divide this lcm, by the factorial formula for prime valuations (at most one per prime power). In both cases $Au+ly=n\mathbf1$. Since all the $A_i$ occur and $A$ is invertible, all edges are distinct. Any isolated vertices may be discarded.

If every edge were balanced, the red counts $v_i$ among the $A_i$ groups and $j$ in the filler group would satisfy
$$
Av+jy=(n/2)\mathbf1,\qquad 0\le j\le l.
$$
At coordinate $w$, inversion gives $v_w=(n/2-j)/s$ in the first case and $v_w=(n/2+j)/s$ in the second. In either case
$$
2s v_w=q' s+(l-2j)\quad\text{or}\quad q's-(l-2j),
$$
where $q'$ is odd ($q$ or $q+1$). The quantity on the right lies strictly between the two adjacent even multiples of $s$ around $q's$, a contradiction. This proves the upper bound for $f$.

## 4. Uniform hypergraphs: a lower bound retaining the linear term

We show that for $s$ large, **every** $n$-uniform hypergraph on $k$ edges with $\Delta(k)<s$ admits an equipartition. This will give the other half of (1) by (2). The key point is that we need not bound the full degree of an indecomposable regular multihypergraph: a small residual set of vertices may be left entirely blue.

Discard isolated vertices. Let $P$ consist of the distinct nonzero incidence columns present and let $w$ be their integer multiplicity vector. Then $Pw=n\mathbf1$ and $P$ has at most $2^k-1$ columns. Assume $k\ge1$. Starting from this vector, perform the following real decomposition. Whenever a nonnegative residual vector $w'$ satisfies $Pw'=n'\mathbf1$ with $n'>0$, choose a nonnegative solution $b$ of $Pb=\mathbf1$ supported in $\operatorname{supp}w'$ with minimal support. Such a solution exists by normalization. Its support columns are independent by perturbing along a dependence until a positive coordinate vanishes. Hence the least positive denominator $d$ of $b$ satisfies
$$
1\le d\le\Delta(k)<s
$$
by the minor argument of §1. Subtract the largest possible multiple $\alpha db$ from $w'$ preserving nonnegativity. This removes at least one support coordinate and leaves edge sizes $n'-\alpha d\ge0$. If they are zero, the residual vanishes since no column is zero. Thus
$$
w=\sum_{i=1}^L \alpha_i p_i,\qquad
p_i\in\mathbb Z_{\ge0}^{\,\#\mathrm{cols}(P)},\qquad
Pp_i=d_i\mathbf1,\quad 1\le d_i<s,\quad L<2^k.
$$
This counts just the rays **used**, not all possible supports. Replacing $\alpha_i$ by $\lfloor\alpha_i\rfloor$ gives actual disjoint groups of vertices of profiles $p_i$, because the resulting multiplicity vector is integral and coordinatewise at most $w$. The sum $D_0$ of their degrees exceeds $n-2^k s$.

Group these integer copies by degree $d$, with $a_d$ copies of degree $d$. We have $k=O(\log s)$ by (2) and $\Delta(k)<s$, whereas $n$ grows at least exponentially in $s$. In particular $D_0>3n/4$ and some degree $j$ satisfies $ja_j\ge D_0/(s-1)>s^2$ for large $s$. Moreover $j\mid n/2$.

Temporarily reserve all copies of degree $j$. For each other degree $d$ pack its copies into packages of $j$ copies each, discarding the remainder, so that each package has degree $jd<s^2$ divisible by $j$. Total degree discarded here is below $s^3$, leaving more than $n/2$ in packages and reserve combined. If the packages alone have degree at most $n/2$, take all of them and fill the gap from the reserve. Otherwise take a prefix in any order, stopping just before the first package that would exceed $n/2$. The gap is below $s^2$, and the reserve covers it. In either case the gap is a nonnegative multiple of $j$, so an exact fill is possible. Color the selected vertices red and every other vertex blue. Each edge has exactly $n/2$ red vertices, as required. $\square$

## Reproducibility

The [finite diagnostic](checks/REPLAY.md) checks two signed radices, the determinant and denominator of the resulting binary matrices, and both remainder constructions. No computation is required for (1).

## References

1. N. Alon, D. J. Kleitman, C. Pomerance, M. Saks and P. Seymour, [*The smallest $n$-uniform hypergraph with positive discrepancy*](https://doi.org/10.1007/BF02579446), Combinatorica **7** (1987), 151–160. [Author copy, §§1 and 3–5](https://math.dartmouth.edu/~carlp/alonetal.pdf#page=3).
2. N. Alon and V. H. Vũ, [*Anti-Hadamard matrices, coin weighing, threshold gates, and indecomposable hypergraphs*](https://doi.org/10.1006/jcta.1997.2780), Journal of Combinatorial Theory, Series A **79** (1997), 133–160. [Author copy, §4](https://web.math.princeton.edu/~nalon/PDFS/av1.pdf#page=21).
3. D. Cherkashin and F. Petrov, [*On small $n$-uniform hypergraphs with positive discrepancy*](https://doi.org/10.1016/j.jctb.2019.04.001), Journal of Combinatorial Theory, Series B **139** (2019), 353–359. [Preprint, §§1 and 4](https://arxiv.org/pdf/1706.05539#page=4).
4. [*Anti-Hadamard matrices and consecutive binary determinants at every order*](../../algebra-and-coding/r210-anti-hadamard-all-orders/PROOF.md), companion manuscript, §§1, 2 and 4.
5. R. C. Baker, G. Harman and J. Pintz, [*The difference between consecutive primes, II*](https://doi.org/10.1112/plms/83.3.532), Proceedings of the London Mathematical Society **83** (2001), 532–562, Theorem 1.
