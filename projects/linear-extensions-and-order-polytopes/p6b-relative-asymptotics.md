# Polynomial factors for extremal linear extensions

> **Verification campaign (2026-12):** VERIFIED — [report](../../review/reports/r018.md)

**Notation (added in the verification campaign).** For a poset $P$ on $n$ elements, $e(P)$ is its number of linear extensions and $m(P)$ its number of comparable unordered pairs. As in [McDiarmid, Penman and Iliopoulos, §1](https://arxiv.org/pdf/1603.02901v1#page=2),
$$
 f^+(n,\delta)=\max_{m(P)\ge\delta\binom n2}e(P),\qquad f^-(n,\delta)=\min_{m(P)\le\delta\binom n2}e(P).
$$
For a graph $G$ on $n$ vertices, $K(G)\subset[0,1]^n$ is the body of nonnegative labels whose sum over every clique is at most one, and $p_G=1-2|E(G)|/n^2$ is the proportion of ordered nonadjacent pairs, the diagonal included (so a complete multipartite graph with part proportions $x_i$ has $p_G=\sum_i x_i^2$). By Stanley's transfer $e(P)/n!=|K(\text{comparability graph of }P)|$. A poset with $m(P)\ge(1-p)\binom n2$ has comparability graph with $p_G\le p_n:=p+(1-p)/n$, and one with $m(P)\le p\binom n2$ has incomparability graph with $p_G\le p_n$.

**What this entry establishes, and where.** This file proves (1), the sharpness of (1), the two-sided order-of-magnitude estimates (2) with their one-sided limits, and the irrational-phase statement, for every fixed $p$ strictly between consecutive reciprocals $1/k<p<1/(k-1)$, $k\ge2$. The complete multiplicative asymptotics (an explicit $(1+o(1))$ formula, including the rounding phase) are proved in supporting notes that build on §§1–3 here: [three or more parts](supporting/extensions/profile.md), [two parts](supporting/extensions/two.md) (where the corrections for $f^+$ and $f^-$ differ: at $p=17/25$, along $n\equiv3\pmod 5$, $f^+(n,1-p)f^-(n,p)/n!\to27/25$), and [the reciprocal densities $p=1/k$](supporting/extensions/reciprocal.md). The [exact eventual optimizer lists](supporting/extensions/exact.md) for $0<p\le1/2$ (all sufficiently large $n$, no effective threshold) are a further supporting note. All of it rests on the exponential rate and the [stability theorem](supporting/extensions/stability.md) of [the all-density rate](p6a-extremal-rates.md).

Use the notation of [the all-density rate](p6a-extremal-rates.md) and its [stability theorem](supporting/extensions/stability.md). The underlying question is the rate problem of [McDiarmid, Penman and Iliopoulos, §7](https://arxiv.org/pdf/1603.02901v1#page=16). In this supplement $p$ is in an open interval
$$
 1/k<p<1/(k-1),\qquad k\ge2.
$$
Write $v(p)=(a,\ldots,a,b)$ for the collision-$p$ minimum entropy vector with $k-1$ equal larger masses and $0<b<a$. Thus $(k-1)a+b=1$ and $(k-1)a^2+b^2=p$. Let
$$
 H(p)=-\sum_i v_i\log v_i,\qquad
 C(p)=(2\pi)^{(k-1)/2}\sqrt{a^{k-1}b},\qquad
 B(n,p)=C(p)n^{(k-1)/2}e^{-n H(p)} .
$$

**Proposed theorem.** For any sequence of graphs $G$ on $n$ vertices with $p_G=1-2|E(G)|/n^2\to p$, their clique-inequality bodies satisfy
$$
 |K(G)|\le (1+o(1)) B(n,p_G).                                        \tag{1}
$$
This prefactor is sharp. For complete multipartite graphs with $k-1$ parts of a common size and one smaller, with limiting proportions $v(p)$, the ratio tends to one.

Consequently, for the extension extrema in the source, put $p_n=p+(1-p)/n$. Then
$$
 f^+(n,1-p)/n!\asymp_p B(n,p_n),\qquad
 f^-(n,p)\asymp_p B(n,p_n)^{-1}.                                     \tag{2}
$$
The first ratio to the displayed comparison function has limsup at most one, the second has liminf at least one. If $b$ is irrational, equality holds in both statements and neither ratio converges. The estimates give both polynomial powers for all fixed interior $p$, including rational $b$.

## 1. Typical coordinates in a near-extremal graph

Recall that $K(G)$ consists of nonnegative labels with sum at most one on every clique. If $p_G\to p$ and $|K(G)|^{1/n}\to e^{-H(p)}$, stability gives a partition into $k$ parts of proportions $v_i+o(1)$ differing from a complete multipartite graph by $o(n^2)$ edges. Here and below $v_i=v_i(p)$.

We use the following elementary consequence. Under the uniform law on $K(G)$, for any fixed $\epsilon,\eta>0$ and deterministic subsets $A_i$ of the respective parts each of size at least $\eta n$, with probability tending to one each $A_i$ contains linearly many vertices of label at least $v_i-\epsilon$. The assertion also applies to a selection of the parts. In particular these high vertices contain a transversal clique in the selected parts, since the total missing cross edges are $o(n^2)$.

To prove this choose $t=\lfloor\sqrt{n(1+\Delta)}\rfloor$, where $\Delta=o(n)$ bounds the missing cross degrees after excluding $o(n)$ anomalous vertices. Such a bound follows by averaging. Use the $t$th largest label $z_i$ of the nonexcluded vertices in each part. Any selection of $t$ vertices per part contains a transversal clique for large $n$, by greedy choice. Thus $\sum z_i\le1$. Round $z_i$ up to a multiple of $1/n$, and record the fewer than $t$ vertices above the exact threshold in each part. These records cost $\exp(o(n))$ possibilities. They yield a cover by boxes, unrestricted on excluded and recorded vertices and with the rounded bound on all others. By strict concavity the unique maximizer of $\sum_i v_i\log z_i$ on the simplex is $z=v$. Boxes with any threshold bounded away from $v_i$ have volume at most $\exp(-nH(p)-\Omega(n))$, by compactness, including when a threshold tends to zero. On the other boxes take thresholds within $\epsilon/2$ of the target. Their volumes are at most $\exp(-nH(p)+o(n))$. Independent uniform coordinates in such boxes exceed $v_i-\epsilon$ on linearly many sites of each $A_i$ except with probability $\exp(-\Omega(n))$ by the binomial tail bound. Summing and dividing by $|K(G)|$ proves the assertion. This argument uses only the edit estimate and the exponential volume estimate.

## 2. A sharp bound with uniformly few missing cross edges

Suppose a graph is partitioned into $k$ parts of sizes $n_i=(v_i+o(1))n$, with each vertex missing at most $\Delta=o(n)$ neighbors in the other parts. We claim
$$
 |K(G)|\le(1+o(1))\frac{\prod_i n_i!}{n!}.                          \tag{3}
$$
Take independent uniform labels on $[0,1]$. Within each part their indices in decreasing order form a uniform random permutation independent of the ordered values. For these permutations let $T$ be the smallest nonnegative integer for which **each** part's leading vertex extends to a clique using one of the first $T+1$ vertices in each other part. Greedy choice gives $T\le k\Delta$. For $1\le t\le k\Delta$ we have
$$
 \Pr(T\ge t)\le k(C\Delta/n)^t.
$$
Indeed fix the leader of one part. Test whether that leader and the vertices of a common rank $j$ in all other parts form a clique, for $j=1,\ldots,t$. Given the preceding trials' vertices, each new vertex is uniform over the remaining indices of its part. Exposing them successively bounds the conditional failure probability by $C\Delta/n$. Take the union bound over leaders.

Given $T=t$, put $z_i$ equal to the $(t+1)$st largest label in part $i$. For feasibility, if $M_i$ is the largest label there, then
$$
 M_i+\sum_{j\ne i}z_j\le1,\qquad M_i\le z_i+\lambda,\qquad
 \lambda=1-\sum_j z_j\ge0.
$$
These inequalities use the possibly different clique through each leader. Given the index permutations, the ordered values still have their ordinary laws. Integrate the bottom $n_i-1-t$ values up to $z_i$ and the top $t$ values from $z_i$ to $z_i+\lambda$. Their order-simplex factors give an upper bound on the conditional probability of feasibility of
$$
 \begin{split}
 \left(\prod_i\frac{n_i!}{(n_i-t-1)!\,t!}\right)
 \int_{\sum z_i\le1,\ z\ge0}\lambda^{kt}\prod_i z_i^{n_i-t-1}\,dz
 &=\frac{\prod_i n_i!}{n!}\frac{(kt)!}{(t!)^k}\\
 &\le\frac{\prod_i n_i!}{n!} k^{kt}.
 \end{split}
$$
The equality is the Dirichlet integral. Averaging the geometric tail of $T$ gives (3).

## 3. Localizing extremizers by deletion

Define $R(G)=|K(G)|/B(n,p_G)$. First we show that $R(G)$ is bounded on sequences $p_G\to p$. Take a fixed small closed interval $I$ about $p$ inside the same open branch. If a sequence $p_G\to p$ has $R(G)\to\infty$, we can instead extract record examples with a deletion property. Here is a precise localization.

For a graph $G_j$ of that sequence on $n_j$ vertices write $p_j=p_{G_j}$. Maximize
$$
 R(G)\exp(-n(p_G-p_j)^2)
$$
over all graphs on $n\le n_j$ vertices with $p_G\in I$. Take any maximizers. Their orders tend to infinity and $p_G\to p$, since the logarithm of $R(G)$ is bounded above by $o(n)$ uniformly on $I$ by the earlier all-density upper bound and compactness. Their log volumes divided by $n$ tend to $-H(p)$. Removing any one or two vertices leaves the graph inside $I$ for large orders. By maximality the ratio $R(G')/R(G)$ after any such deletion is at most $1+o(1)$, since the exponent of the penalty changes by $o(1)$.

The same deletion property arises if the sequential upper limit of $R$ at $p$ is finite and greater than one. In that case take a sequence realizing this upper limit. More explicitly take the limit of the suprema for $n\ge j$ and $|p_G-p|\le1/j$ as $j\to\infty$. Deleting one or two vertices gives another sequence tending to the same density, so the ratios have upper limit at most one.

In either case take the partition of §1. Delete a vertex $u$ with closed nondegree $r$ (itself plus its nonneighbors) with $r/n\to z$ along a subsequence. Let $G'=G-u$. Taylor expansion and $p_{G'}=(n^2p_G-2r+1)/(n-1)^2$ give
$$
 \liminf\frac{|K(G)|}{|K(G')|}\ge \lim\frac{B(n,p_G)}{B(n-1,p_{G'})}
 =\exp\big(-H(p)-2H'(p)(z-p)\big)=:D(z).
$$
For two deletions with limiting fractions $z_1,z_2$ the same lower bound is $D(z_1)D(z_2)$, by the Taylor calculation for the two successive normalizing factors. This only uses the comparison with the final graph. By differentiating the defining formulas,
$$
 -2H'(p)=\frac{\log a-\log b}{a-b}>0,\qquad D(a)=a,\quad D(b)=b.
$$
Hence $D$ is increasing and $D(z)>z$ for $z>a$, by strict concavity of $\log z$.

For any sequence of vertices $u$ pass to a subsequence on which the proportions of neighbors in each part converge. Let $J$ be the parts in which $u$ has $o(n)$ neighbors. We have $z\ge\sum_{i\in J} v_i$. Since $K(G)$ projects into $K(G')$ with fibers of length at most one, the latter body still has the same exponential rate by the earlier upper bound. Its inherited partition has the same edit property. Apply §1 to the neighborhoods in all parts outside $J$. Their high vertices contain a clique together with $u$ after reinsertion, forcing its label to be at most $\sum_{i\in J}v_i+k\epsilon$ except on an $o(1)$ proportion of the base. Fubini and $\epsilon\downarrow0$ give
$$
 D(z)\le\sum_{i\in J}v_i\le z.
$$
The set $J$ cannot be empty since $D>0$. It cannot have two or more elements, since there is just one small part and the sum would exceed $a$. Thus $J=\{i\}$ and $z=v_i$ by strict increase of $D$. This proves that every vertex has $o(n)$ neighbors in one part and misses $o(n)$ vertices in all other parts, uniformly by the subsequence argument.

Assign every vertex to this distinguished part. Only $o(n)$ vertices change parts by the original edit estimate. The uniform error bounds still hold. Now an edge within part $i$ is impossible for all sufficiently large $n$. Otherwise pass to a subsequence with such an edge, remove both endpoints and apply §1 on the remaining graph to their common neighborhoods in each other part. With probability $1-o(1)$ the two returning labels must have sum at most $v_i+k\epsilon$. Hence the volume ratio is at most $v_i^2/2+o(1)$ after sending $\epsilon$ to zero. The two-deletion lower bound is $D(v_i)^2=v_i^2$, a contradiction.

We are left with independent parts and uniformly few missing cross edges. Thus (3) applies, and $x_i=n_i/n$ satisfy $\sum_i x_i^2\le p_G$. Their Shannon entropy is at least $H(p_G)$ by the minimum-entropy formula and its monotonicity. By Stirling,
$$
 |K(G)|\le(1+o(1))(2\pi n)^{(k-1)/2}
        \sqrt{\prod_i x_i}\exp\Big(n\sum_i x_i\log x_i\Big)
 \le(1+o(1))B(n,p_G).
$$
This contradicts either choice of record sequence and proves (1).

## 4. Consequences and rounding

For complete multipartite graphs the right side of (3) without the $1+o(1)$ is exact by the simplex integral for part maxima. When their proportions have the prescribed equal-large and one-small form they minimize entropy at their own collision probability, giving the sharpness assertion.

For $f^+(n,1-p)$ the comparability graph has parameter $p_G\le p_n$, and the extension count divided by $n!$ equals its clique-body volume. For $f^-(n,p)$ the complement of the comparability graph has parameter at most $p_n$. By the polarity inequality of the earlier proof, the extension count is at least the reciprocal of its clique-body volume. Graphs with parameters bounded away below $p$ give exponentially smaller upper volumes by the earlier rate estimate at a slightly smaller fixed parameter. For parameters converging to $p$, use (1), continuity of $C$ and strict decrease of $H$. This proves the claimed one-sided bounds, also for the corresponding extrema of the graph volumes.

For the other directions choose the small part of size $j$ and split $n-j$ among the $k-1$ larger parts as evenly as possible. Let $j$ be the first integer starting at $\lceil n b(p_n)\rceil$ for which the proportion vector has sum of squares $\le p_n$. At most one extra step is needed for large $n$. Indeed the equal split at real $j$ gives collision $(j/n)^2+(1-j/n)^2/(k-1)$, whose derivative in $j/n$ is bounded strictly below zero here, and integer balancing adds only $O_k(1/n^2)$. The resulting proportions are within $O_k(1/n)$ of the optimum. Their entropy exceeds $H(p_n)$ by $O_p(1/n)$. Taking these sizes as successive antichain layers or as disjoint chains gives (2) by Stirling.

Finally if $b(p)$ is irrational, $n b(p_n)=n b(p)+(1-p)b'(p)+O_p(1/n)$. By irrational rotation there is a subsequence on which the upward rounding error tends to zero but is much larger than $1/n$. On this subsequence the first integer works, and the entropy slack is $o(1/n)$ since the first-order effects of balancing the large parts cancel. This yields the claimed limsup and liminf equalities.

Conversely, suppose either extremal ratio tends to one along a subsequence. The corresponding graphs (complements in the second case) have $|K(G)|/B(n,p_n)\to1$. Therefore $p_G\to p$ and $R(G)\to1$ by the sharp upper bound and monotonicity as above. The deletion property in §3 holds again since (1) now bounds the ratio of every deleted graph. The entire argument of §3 through (3) therefore applies. In particular there are independent parts with proportions $x_i\to v_i$, $\sum x_i^2\le p_n$, and
$$
  n\left(-\sum_i x_i\log x_i-H(p_n)\right)\to0
$$
by (3) and Stirling. Write $a_n=a(p_n)$, $b_n=b(p_n)$, $u=x_k-b_n$, and $w_i=x_i-a_n$ for $i<k$. The identity $\sum_{i<k} w_i=-u$ and the collision constraint give
$$
   u^2+\sum_{i<k} w_i^2\le 2(a_n-b_n)u.
$$
In particular $u\ge0$. Taylor expansion of the entropy difference now gives
$$
  -\sum_i x_i\log x_i-H(p_n)
   =u\log(a_n/b_n)-\frac{1}{2a_n}\sum_{i<k}w_i^2+O_p(u^{3/2})
   \ge \left(\log(a/b)-\frac{a-b}{a}+o(1)\right)u.
$$
The limiting coefficient is strictly positive, so $n u=o(1)$. Thus saturation requires an integer in $[n b_n,n b_n+o(1)]$. Irrational rotation also supplies a subsequence with fractional part tending to $1/2$, along which both ratios stay bounded away from one. Together with the preceding saturation subsequence this proves nonconvergence. $\square$

For the complete relative estimates see [the three-or-more-part formula](supporting/extensions/profile.md), [the two-part formula](supporting/extensions/two.md), [the reciprocal endpoints](supporting/extensions/reciprocal.md) and [the source notes](supporting/extensions/prefactor-prior.md).

For $0<p\le1/2$ see also the [exact eventual optimizer lists](supporting/extensions/exact.md) for the two complementary objectives.

## Prior work and what is new

*(Added in the verification campaign, December 2026.)* The question is the rate problem of [McDiarmid, Penman and Iliopoulos (arXiv 1603.02901, Order 35 (2018) 403–420), §7](https://arxiv.org/pdf/1603.02901v1#page=16), who bound $(f^+(n,\delta)/n!)^{1/n}$ and $f^-(n,\delta)^{1/n}$ between non-matching constants and ask whether the constants $c_i(\delta)$ can be improved; they do not ask for polynomial or constant factors. The exponential rates $e^{-H}$ and the stability theorem used throughout are this project's own [P6a](p6a-extremal-rates.md) and its [stability note](supporting/extensions/stability.md). Credited ingredients: Stanley's identification of $e(P)/n!$ with the chain-polytope volume (Discrete Comput. Geom. 1 (1986)); the polarity inequality for anti-blocking bodies (Saint-Raymond), as used in P6a; the Dirichlet integral; Stirling's formula; and, in the supporting notes, the volume recurrence of [Lee and Ju (arXiv 1507.07623), Theorem 2.3](https://arxiv.org/pdf/1507.07623#page=2) behind the bound $1/(h+1)$ for $h$ pair constraints, and [Fishburn and Trotter (1992), Theorem 2](https://trotter.math.gatech.edu/papers/76.pdf) (the star is the unique maximizer with fewer than $n$ comparable pairs) in the exact optimizer lists.

What this writeup adds: the polynomial factor $n^{(k-1)/2}$ and the constant $C(p)$ in the sharp general-graph bound (1), the order-of-magnitude asymptotics (2) for both extrema, and the non-convergence at irrational $b(p)$; the supporting notes add the full $(1+o(1))$ formulas with their rounding phase, the differing two-part corrections, the reciprocal densities and the exact eventual optimizers. A search of arXiv, the web and Zenodo in December 2026 (see the [review report](../../review/reports/r018.md)) found no earlier work with prefactors or constant factors for these extrema at fixed density.

## Reproducibility

The proofs use no computation. The bundled [`resonance.py`](supporting/extensions/resonance.py) is a sanity check only: it counts linear extensions of the two constructions of the $p=17/25$ example exactly for $n=8,13,18,23$ and checks the finite candidate arithmetic behind the multipliers $9/10$, $5/6$ and the ratio $27/25$ for $n=53,103,203,503$. It does not optimize over posets. Run from the repository root with Python 3.10 or later and no extra packages:

```
python3 projects/linear-extensions-and-order-polytopes/supporting/extensions/resonance.py
```

Expected last line `Profile comparisons passed: 9/10, 5/6, ratio 27/25.`; runtime under one second.
