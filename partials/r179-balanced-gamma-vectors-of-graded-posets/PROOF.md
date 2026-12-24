# Balanced gamma vectors for graded posets with few levels

**Scope.** This is a proposed partial result in the direction of [Nevo and Petersen, Conjecture 6.3](https://arxiv.org/abs/0909.0694v3), concerning the gamma vectors of flag homology spheres. For graded posets the descent polynomial is the $h$-polynomial of the Reiner–Welker equatorial sphere. Those spheres need not be flag. Our result applies whether or not they are flag.

[Shi and Wang, Theorems 1 and 3](https://arxiv.org/abs/2611.24720v2) already construct balanced complexes in rank one, including for the zigzag polynomials in [Petersen–Zhuang, Conjecture 6.1(c)](https://arxiv.org/abs/2403.07181v4). Their construction needs no root hypothesis. The relation to equatorial spheres is recalled in their §4 and Corollary 18. Here we permit a growing number of levels, subject to a hypothesis on the gamma coefficients.

**Theorem.** For all sufficiently large $n$, let $P$ be a graded poset on $n$ elements with $R\le n/(1000\log n)$ levels (each maximal chain has $R$ elements). All logarithms are natural. Write the descent polynomial of its naturally labeled linear extensions as
$$
 H(t)=\sum_{k=0}^d g_k t^k(1+t)^{n-R-2k},\qquad g_d\ne0.
$$
Suppose $H$ has only real zeros. Then $(g_0,\ldots,g_d)$ is the face vector of a simplicial complex properly colored with $d$ colors. In particular it satisfies the Frankl–Füredi–Kalai inequalities in the actual gamma degree.

It suffices that $b_k=g_k/\binom dk$ be positive and log-concave. Indeed, $H$ is reciprocal with constant term one, and real zeros must be negative. Pairing inverse zeros gives factors $(1+t)^2+u t$ with $u>0$ apart from the factors $1+t$. Thus $\sum g_k x^k$ is a product of $d$ factors $1+ux$, and Newton's inequalities apply.

**Example.** This applies unconditionally to products of two chains $[a]\times[b]$ with $ab$ sufficiently large and $\min(a,b)\ge2000\log(ab)$, since $R=a+b-1$. Indeed the column-strict labeling, decreasing down each column and increasing along each row, has a real-rooted descent polynomial by [Brenti's theorem as stated by Chen, Yang and Zhang, Theorem 3.3](https://arxiv.org/abs/1601.05863v1). That polynomial is $t^{a-1}H(t)$, as follows by adding $i-1$ to weak map values in row $i$ to make columns strict, using the same generating function argument as below.

## Two large coefficients

Put $W=n/R$ and denote the rank sizes by $m_1,\ldots,m_R$. We first show
$$
 l=\sum_i\left\lfloor\frac{m_i-1}{2}\right\rfloor\ge n/2-R,\qquad
 b_l\ge (c_0 W)^n                                                   \tag{1}
$$
for an absolute $c_0>0$. We include the argument for the coefficientwise comparison with products of Eulerian polynomials, a special case of the sign-graded decomposition method of Brändén.

Relabel elements of even rank (starting with rank zero) below those of odd rank, in arbitrary orders within the parity classes. The new descent polynomial is $t^{\lfloor(R-1)/2\rfloor}H(t)$. Indeed the usual $P$-partition identity counts weakly increasing maps to $[q]$ with a strict increase at every cover whose label decreases. These are precisely the covers entering positive even ranks. Adding $\lfloor r/2\rfloor$ at rank $r$ bijects weak maps into $[q-\lfloor(R-1)/2\rfloor]$ with these maps, as is seen by extending each element to a maximal chain. For completeness, the identity is obtained by sorting elements by map value with ties broken by increasing label. Each extension with $j$ descents contributes $t^{j+1}/(1-t)^{n+1}$ to the generating series over $q\ge1$.

Partition the relabeled extensions by their ordered lists of maximal consecutive blocks of constant rank parity, retaining the sets in each block. Within each block every permutation is allowed, since comparable elements of the same parity require an intervening element of opposite parity. The number of blocks is $R+2s$ for some $s\ge0$, by following a maximal chain and checking the endpoint parities. The contribution to $H$ after removing the shift is therefore $t^s\prod_B E_{|B|}(t)$, with $E_m$ the ordinary descent polynomial of permutations on $m$ letters. All contributions have the same symmetry center and nonnegative gamma coefficients. In particular we may keep just the list of rank levels in order.

The top gamma coefficient of $E_m$ at degree $\lfloor(m-1)/2\rfloor$ is at least $m!/4^m$. Indeed the classical Foata–Schützenberger interpretation counts words with no double descent and no final descent. For odd $m$ all down-up alternating words qualify, and placing the larger half on the peaks gives at least $m!/2^m$ choices. For even $m$ append the largest letter to the odd construction, giving at least $(m-1)!/2^{m-1}$. See [Nevo–Petersen, Theorem 3.1](https://arxiv.org/abs/0909.0694v3) for the interpretation. Multiplying, using $\prod_i m_i!\ge (W/e)^n$ by convexity, and dividing by $\binom dl\le 2^n$ proves (1).

For a second bound put $j=\#\{i:m_i\ge4\}$. Then
$$
 1\le j\le R,\qquad \log b_j\ge n/4.                            \tag{2}
$$
In the product for the rank list take the first gamma coefficient $2^m-2m\ge 2^{m-1}$ of each $E_m$ with $m\ge4$, and the constant coefficient otherwise. The formula follows by counting permutations with one descent as pairs of increasing runs. We have $g_j\ge 2^{n-4R}$ since the smaller ranks contain at most $3R$ elements. Normalization costs at most $R\log n\le n/1000$ in logarithms, proving (2).

## The beginning of the sequence

Write $a_k=b_k/b_{k-1}$, so $a_1\ge\cdots\ge a_d$. We need
$$
 \log(a_1/a_2)\ge 1/n.                                             \tag{3}
$$
Let $N$ count order ideals. The largest rank gives $N\ge2^W\ge n^{600}$ since each subset of that rank generates a different ideal. The $P$-partition identity at $q=2$ gives $g_1=N-(n+1)-(n-R)$.

Two independent uniform ideals are incomparable with probability at least $10/n$ for large $n$. Indeed, group ideal sizes into consecutive intervals each containing 20 integers, apart from a possible shorter last interval. The probability of landing in the same interval is at least $1/\lceil(n+1)/20\rceil$ by Cauchy–Schwarz. For each fixed first ideal, a comparable second ideal in its interval differs in at most 20 places, giving at most $(n+1)^{20}$ possibilities, negligible compared with $N/n$.

The number of weak maps to $[3]$ equals the number of ordered pairs of nested ideals $I\subseteq J$. This is $(N^2\Pr(\text{comparable})+N)/2$ and is at least $g_2$ by the same generating function. Consequently
$$
 \frac{a_2}{a_1}=\frac{2d}{d-1}\frac{g_2}{g_1^2}
 \le (1+3/n)(1-10/n+o(1/n))
$$
since $d\ge l\ge n/2-R$. This proves (3).

## Rounding the color classes

Given $T\ge d$ vertices, let $x_1,\ldots,x_d$ be the sizes of $d$ color classes differing by at most one. For any positive size vector $x$ put
$$
 U_i=\frac{e_i(x)}{\binom di},\qquad
 B_i=U_i^{1/i},\qquad q_i=U_i/U_{i-1}\quad(1\le i\le d),
$$
where $e_i$ is the elementary symmetric polynomial and $U_0=1$. Thus for integer sizes $\binom di B_i^i$ counts the $i$-sets meeting each class at most once. Write $B_i(T)$ for the nearly equal sizes above. We claim
$$
 B_k(T)-B_{k+1}(T)\le 4/d,\qquad
 B_k(T+1)-B_k(T)\le 2/d\qquad (1\le k<d).                         \tag{4}
$$
For the first bound, sample an $i$-subset of indices with probability proportional to the product of its entries. Write $p_h(i)$ for the inclusion probability of index $h$. Then $q_{i+1}$ equals the expected average of the unused entries, by counting extensions of a subset by one index. Also $p_h(i)$ is nondecreasing in $i$, since its odds are
$$
 x_h e_{i-1}(x_{\ne h})/e_i(x_{\ne h}),
$$
nondecreasing by Newton's inequalities, with the endpoint probabilities zero and one. Thus passing from the unused weights $1-p_h(i-1)$ to $1-p_h(i)$ removes nonnegative weights of total one. Their weighted mean changes by at most $(\max x_h-\min x_h)/(d-i)$.

When $m=\lfloor T/d\rfloor\ge1$, the entries lie in $[m,m+1]$. For $i\le d/2$ this gives $q_i-q_{i+1}\le 2/d$. For $i>d/2$ apply the same bound on the change of mean at $d-i$ to the reciprocal vector. Its ratios are the reversed reciprocals, by complementing subsets. Its range is at most $1/(m(m+1))$, so
$$
 \frac1{q_{i+1}}-\frac1{q_i}\le\frac{2}{dm(m+1)},\qquad
 q_i-q_{i+1}\le 4/d.
$$
Since $m\le q_i\le m+1$, this yields
$$
 \log\frac{B_k}{B_{k+1}}
 =\frac{\sum_{i=1}^k\log(q_i/q_{k+1})}{k(k+1)}
 \le \frac{2}{md}.
$$
As $B_k\le m+1$, the first bound in (4) follows. To increase $T$ by one, add to a smallest class $h$. With the other entries fixed, $B_k$ is a concave function of $x_h$ since $e_k$ is affine in that variable. Its initial derivative is $B_k p_h(k)/(k x_h)\le 2/d$, because a smallest class has the smallest inclusion probability by exchanging indices, hence $p_h(k)\le k/d$. This proves (4).

## Integer face inequalities

Set $A_k=b_k^{1/k}$ for $1\le k\le d$. For $1\le k<d$ the local colored shadow bound holds if either
$$
 (k+1)g_{k+1}\le g_k,\qquad\text{or}\qquad
 A_k\ge1\quad\text{and}\quad A_k-A_{k+1}\ge6/d.                     \tag{5}
$$
In the first case take disjoint properly colored $(k+1)$-sets. In the second take the largest integer $T\ge d$ with $B_k(T)\le A_k$, which exists since $B_k(d)=1$ and $B_k(T)\to\infty$. By (4),
$$
 B_{k+1}(T)\ge B_k(T+1)-6/d>A_k-6/d\ge A_{k+1}.
$$
There are enough properly colored $(k+1)$-sets to take any $g_{k+1}$ of them. Their shadow contains at most $\binom dk B_k(T)^k\le g_k$ sets. By the [colored Kruskal–Katona theorem of Frankl, Füredi and Kalai, Theorem 1.2](https://doi.org/10.7146/math.scand.a-12231), these separate shadow bounds suffice simultaneously. The empty face count is one.

Assume the first bound in (5) fails, so $a_{k+1}>1/(d-k)\ge1/n$. Then
$$
 A_k\gg W^2.                                                       \tag{6}
$$
For $k\le l$ this follows from $A_k\ge A_l$ and (1), since $b_0=1$ and the $a_i$ are nonincreasing. For $k>l$, $b_k\ge b_l n^{-(k-l)}$ and $k-l\le R$, so (1) still gives (6) as $R\log n\le n/1000$ and $k\le n/2$.

Now
$$
 \log\frac{A_k}{A_{k+1}}
 =\frac{\sum_{i=1}^{k}\log(a_i/a_{k+1})}{k(k+1)}.
$$
If $\log A_k\ge W/8$, then $A_k\ge n^{125}$. The first summand in the numerator is at least $1/n$ by (3), so $A_k-A_{k+1}\gg A_k/n^3$.

Otherwise $k>j$ by (2), since $\log A_j\ge n/(4j)\ge W/4$. The first $j$ summands total
$$
 \log b_j-j\log a_{k+1}\ge n/4-j\log A_k\ge n/8.
$$
Thus $A_k-A_{k+1}\gg A_k/n\gg W^2/n$ by (6). In both estimates we used $1-e^{-x}\gg\min(x,1)$ for $x\ge0$. Since $d\ge n/2-R$ and $W\to\infty$, either estimate gives the second condition in (5) for large $n$. This proves the theorem.

**Limits and priority.** The proof does not establish log-concavity of $b_k$ for general graded posets. It gives no finite threshold. Searches on 12 December 2026 for equatorial spheres, balanced simplicial complexes, graded posets and the Shi–Wang preprint in arXiv, OpenAlex, Zenodo and GitHub repository metadata found the rank-one result cited above. The rounding criterion of [Mu and Welker, Theorem 3.4](https://arxiv.org/abs/2503.24076v2) concerns ordinary uncolored face vectors. No general growing-level theorem was located. Search coverage is incomplete, including rate-limited requests. This is an internally derived draft without external verification.
