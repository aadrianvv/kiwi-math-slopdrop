# Sharp exponential rates for linear extensions at all comparability densities

> **Verification campaign (2026-12):** VERIFIED — [report](../../review/reports/r012.md)

For a fixed $0<\delta<1$ and a poset $P$ on $n$ elements, let $e(P)$ count linear extensions and $m(P)$ comparable unordered pairs. As in [McDiarmid, Penman and Iliopoulos, §1 and §7](https://arxiv.org/pdf/1603.02901v3), put
$$
 f^+(n,\delta)=\max_{m(P)\ge\delta\binom n2}e(P),
 \qquad f^-(n,\delta)=\min_{m(P)\le\delta\binom n2}e(P).
$$
We obtain the following limits at every density, with the function $h$ specified in (1).
$$
 \lim_{n\to\infty}(f^+(n,\delta)/n!)^{1/n}=e^{-h(1-\delta)},
 \qquad
 \lim_{n\to\infty} f^-(n,\delta)^{1/n}=e^{h(\delta)}.
$$
The extremal examples up to a subexponential factor are successive antichain layers and disjoint chains respectively. Their sizes asymptotically follow the minimum-entropy probability vector with prescribed collision probability.

See the [finite degree inequalities and exact equality cases](p6d-degree-bounds.md), the [stability theorem](supporting/extensions/stability.md) for all interior densities and the [priority notes](supporting/extensions/entropy-priority.md).

For relative errors tending to zero, see [the sharp volume upper bound](p6b-relative-asymptotics.md), [reciprocal densities](supporting/extensions/reciprocal.md), [three or more unequal parts](supporting/extensions/profile.md), [two unequal parts](supporting/extensions/two.md) and [additional sources](supporting/extensions/prefactor-prior.md). Together they give multiplicative asymptotics for both extrema at every fixed interior density.

All logarithms are natural. Let $h(x)$, $0<x\le 1$, denote the minimum Shannon entropy of a finite probability vector of collision probability $x$, meaning the sum of its squared masses.

## Statement

*(Added in the verification campaign; it collects what the sections below prove.)* Posets are finite, $e(P)$ is the number of linear extensions of $P$ and $m(P)$ the number of comparable unordered pairs. For a graph $G$ on $n$ vertices, $K(G)$ is the clique-constrained body and $S(G)$ the stable set polytope defined in the section "From entropy to a graph", and $|\cdot|$ is volume. $h$ is given explicitly by (1).

1. **Posets.** For every fixed $0<\delta<1$, with $f^\pm$ as above (the definitions of McDiarmid, Penman and Iliopoulos, arXiv:1603.02901v3, p. 2),
```math
 \lim_{n\to\infty}\Big(\frac{f^+(n,\delta)}{n!}\Big)^{1/n}=e^{-h(1-\delta)},
 \qquad
 \lim_{n\to\infty} f^-(n,\delta)^{1/n}=e^{h(\delta)}.
```
2. **Graphs.** For every graph $G$ on $n$ vertices and every $x\in K(G)$, $-\frac1n\sum_i\log x_i\ge h(1-2|E(G)|/n^2)$. If $0<p<1$ and $\limsup_n(1-2|E(G_n)|/n^2)\le p$, then $\limsup_n|K(G_n)|^{1/n}\le e^{-h(p)}$, which is (4). Consequently, for any graphs $G_n$ with $|E(G_n)|/\binom n2\to\delta\in(0,1)$, $\limsup|K(G_n)|^{1/n}\le e^{-h(1-\delta)}$ and $\liminf(n!\,|K(G_n)|)^{1/n}\ge e^{h(\delta)}$. The same bounds hold with $S(G_n)$ in place of $K(G_n)$, and all four are attained by comparability graphs.
3. **Source conjectures.** Since $h(1/k)=\log k$, Conjecture 13(a) of McDiarmid, Penman and Iliopoulos (arXiv v3, §7, p. 18) holds. Their Conjecture 12(a), $(f^+(n,1/k)/n!)^{1/n}\to1-1/k$, holds for $k=2$; for $k\ge3$ the limit at density $1/k$ is $e^{-h(1-1/k)}<1-1/k$ (for $k=3$, about $0.597$), while the value $1-\delta$ is the limit at the density $\delta=1-1/k$ of their balanced antichain example $\tilde A(n,k)$. The parts (b) of both conjectures (exact extremality) are not addressed here.

Stability (which near-extremal posets and graphs occur) is in the supporting note [stability.md](supporting/extensions/stability.md), not in this file.

## Lean verification of the extremal rates

[The Lean theorem](../../formalization/KiwiLean/P6a.lean) proves both limits
at every fixed interior density. It includes the [entropy minimum and its
attainment](../../formalization/KiwiLean/P6a/Entropy.lean) and the [bounds
for clique polytopes of arbitrary graphs](../../formalization/KiwiLean/P6a/GraphRates.lean).
The [stable-set bounds](../../formalization/KiwiLean/P6a/StableVolume.lean)
use the [convex hull of independent-set indicators](../../formalization/KiwiLean/P6a/StableGridHull.lean).
The [replay](../../formalization/replays/check-p6a.sh) also checks
[stability](supporting/extensions/stability.md#the-finite-lean-proof).

The formal proof counts points on a mesh of width $1/k$. For a
clique polytope, [the inner and outer cube counts](../../formalization/KiwiLean/P6a/GridVolume.lean)
divided by $k^n$ converge to the same value. The [Stanley map](../../formalization/KiwiLean/P6a/Stanley.lean)
is a bijection on each mesh. To prove the lower bound we use
[discrete pyramids](../../formalization/KiwiLean/P6a/Pyramid.lean) for
$G$ and its complement. Given a positive feasible vector $x$, a point
from the section omitting $i$ is lifted to height $t$ in coordinate $i$.
Add $\lfloor t x_j/x_i\rfloor+1$ to every other coordinate $j$.
The resulting vector $z$ has $z_i/x_i$ as its unique minimum normalized
coordinate, so different sections give disjoint images. The additive
grid enlargement is bounded in terms of the dimension and disappears
in the limit. Applying the same injection to the stable-set grid on the
complement gives the stronger product bound $n!|K(G)||S(\overline G)|\ge1$.

## The scalar inequality

On $[1/(k+1),1/k]$ with $k\ge1$, the minimum is attained by $k$ equal entries and one possibly smaller one. More precisely, for $0\le t\le1$,
$$
 x=\frac{k+t^2}{(k+t)^2},\qquad
 h(x)=\log(k+t)-\frac{t\log t}{k+t}.
 \tag{1}
$$
Here $0\log0=0$. For completeness minimize in any fixed feasible dimension by compactness, restricting to the positive support at a minimum. If not all entries coincide, the two constraint gradients are independent. Lagrange multipliers give $-1-\log z=\lambda+2\mu z$ for each positive entry $z$, hence at most two values $a>b>0$. If the smaller value were repeated, the tangent vector giving opposite infinitesimal changes on two such coordinates would have strictly negative Lagrangian second variation, since
$$
 -1/b-2\mu=-1/b+\frac{\log(a/b)}{a-b}<0.
$$
This contradicts the necessary second-order condition for a constrained minimum. The form follows, and the same value works in every feasible dimension since $k$ is determined by the indicated interval, with consistent endpoints. In particular $h$ is continuous and strictly decreasing, with $h(x)\ge-\log x$ by Jensen.

**Lemma.** For independent identically distributed random variables $X,Y$ of finite support in $(0,1]$,
$$
 \mathbf E h(X)\ \ge\ h\big(\mathbf E\max(X,Y)\big).
 \tag{2}
$$

First we show that at any interior point $x$ of a branch in (1), and any $x\le y\le1$,
$$
 h(x)-h(y)\le 2(y-x)|h'(x)|.                                           \tag{3}
$$
Differentiation gives
$$
 2|h'(x)|=(k+t)\frac{\log(1/t)}{1-t}.
$$
This is increasing with $x$ on this branch. Indeed, as a function of $t$ its derivative has the sign of $(k+1)\log(1/t)-(k+t)(1-t)/t$, which is nonpositive by $\log(1/t)\le(1/t-t)/2$ and $(k+1)(1+t)\le 2(k+t)$. Thus $h$ is concave on the branch and we need only check (3) at the right endpoint $y=1/k$ to obtain the whole range $x\le y\le1/k$. Directly,
$$
 2(1/k-x)|h'(x)|-[h(x)-\log k]
 =\frac{t}{k}\frac{\log(1/t)}{1-t}-\log(1+t/k)\ge0 .
$$
For $y>1/k$ we have
$\log k-h(y)\le\log(ky)\le k(y-1/k)$
and $2|h'(x)|\ge k$, which proves (3) in general.

Suppose that $X$ takes two values $a<b$, with mass $\lambda$ at $a$. Then $\mathbf E\max(X,Y)=b-\lambda^2(b-a)$. With $x=b-\lambda^2(b-a)$, (3) says that
$$
 \lambda\longmapsto
 \frac{h(b-\lambda^2(b-a))-h(b)}{\lambda}
$$
has nonnegative derivative on each branch for $0<\lambda<1$. By continuity it is nondecreasing. Comparing to $\lambda=1$ proves (2).

Finally, on probability laws with a given finite support set and fixed $\mathbf E h(X)$, the functional $\mathbf E\max(X,Y)$ is concave in the law, since it is
$\int_0^1(1-\Pr(X\le z)^2)\,dz$.
It attains its minimum at an extreme point of this probability polytope. At most two entries there are positive, by the two linear constraints. Since $h$ decreases, this proves (2).

## From entropy to a graph

For a graph $G$ on $n$ vertices let $S(G)$ be the convex hull of indicators of stable sets, and
$$
 K(G)=\{x\in\mathbb R^n_{\ge0}:\sum_{i\in A} x_i\le1 \text{ for every clique }A\}
 \supseteq S(G).
$$
Take a maximizer $x\in K(G)$ of $\sum_i\log x_i$, necessarily with positive entries. Put $y_i=1/(n x_i)$. The gradient of this objective divided by $n$ is $y$, so $y$ is a nonnegative linear combination of the indicator vectors of tight cliques. Indeed otherwise a separating direction increases the objective without increasing any tight constraint. Taking scalar products with $x$ shows that the coefficients sum to one. Thus $y$ consists of the vertex marginals of a random tight clique $A$.

Take an independent copy $B$, and put $c_A=\sum_{i\in A}x_i^2$. For any supported pair $A,B$ and any $i\in A$ the neighbors of $i$ within $B$, together with $i$, form a clique. Since $B$ is tight, subtracting its members adjacent to $i$ leaves
$$
 \sum_{\substack{j\in B:\ j=i\text{ or }ij\notin E(G)}}x_j\ge x_i.
$$
Multiplying by $x_i$ and summing over $A$, and then interchanging the roles of the cliques, shows that the total weight $x_i x_j$ of such pairs in $A\times B$ is at least $\max(c_A,c_B)$. Its expectation is $1-2|E(G)|/n^2$, using $x_i y_i=1/n$ and counting ordered pairs including the diagonal. Consequently
$$
 -\frac1n\sum_i\log x_i
 =\mathbf E\left[-\sum_{i\in A}x_i\log x_i\right]
 \ge\mathbf E h(c_A)
 \ge h\big(1-2|E(G)|/n^2\big).
$$
This bounds the normalized log product for every vector in $K(G)$, in particular giving a lower bound for uniform graph entropy.

## Clique-polytope volumes for arbitrary graphs

Let $G_n$ be arbitrary graphs on $n$ vertices with $\limsup_n (1-2|E(G_n)|/n^2)\le p$, where $0<p<1$. We claim
$$
 \limsup_n |K(G_n)|^{1/n}\le e^{-h(p)}.                                  \tag{4}
$$
Here polytope size denotes ordinary volume. This step is needed because an upper bound on the product at one point of $K(G_n)$ does not by itself give the desired volume bound.

We use an elementary dense case of the hypergraph container principle. For fixed $r\ge1$ and $\zeta>0$, in any $r$-uniform hypergraph on $M$ vertices there is a family of at most $(M+1)^{O_{r,\zeta}(1)}$ containers such that every independent set is contained in some container and each container induces at most $\zeta M^r$ edges.

For $r=1$ take all vertices not forming singleton edges. Suppose $r\ge2$. Start with all vertices available. At any current set, the vertices of induced degree below $\zeta M^{r-1}$ together induce at most $\zeta M^r$ edges, so add them as one possible container. If the independent set being enclosed includes a vertex of higher or equal degree, choose such a vertex $v$, branching over all choices. Its link, consisting of the edges containing $v$ with $v$ removed, is $(r-1)$-uniform. The independent set is also independent in this link on the current vertex set, in which $v$ itself is isolated. By induction branch over containers of the link inducing at most $(\zeta/2)M^{r-1}$ edges, and continue inside each of them. Each such branch removes at least $\zeta M/2$ vertices, since each removed vertex accounts for at most $M^{r-2}$ removed link edges. The bounded depth and polynomial branching prove the assertion. Consequently for fixed $r$ we may let $\zeta\downarrow0$ sufficiently slowly to obtain $\exp(o(M))$ containers, each inducing $o(M^r)$ edges.

Fix an integer $m\ge2$, $0<\tau<1$ and an integer $R\ge m/\tau$. Use the $n(R+1)$ vertices $(i,j/R)$, $1\le i\le n$, $0\le j\le R$. For each $2\le r\le m$, put an $r$-edge whenever the first coordinates are distinct and form a clique of $G_n$ and the second coordinates sum to more than one. If $z\in K(G_n)$, then its rounded graph
$$
 \{(i,\lfloor Rz_i\rfloor/R):1\le i\le n\}
$$
is independent in every such hypergraph. Intersect one container from each family. This gives $\exp(o(n))$ sets covering the possible rounded graphs by inclusion, each inducing $o(n^r)$ edges of each size $r\le m$, uniformly for the fixed $m,R$. Discard sets missing an entire first-coordinate fiber. In each remaining set let $a_i$ be the largest allowed second coordinate over $i$. Thus $K(G_n)$ lies in the union of the corresponding boxes of side lengths $a_i+\tau/m$.

For any such box sample $m$ distinct vertices uniformly, obtaining an induced graph $H$. With probability $1-o_n(1)$, the restriction of $a$ belongs to $K(H)$. Indeed a violating clique of size $r$ gives one of the indicated $o(n^r)$ edges, each having all its first coordinates sampled with probability $O_m(n^{-r})$. On this event the restriction of $(a_i+\tau/m)/(1+\tau)$ also lies in $K(H)$, by convexity using the constant vector $1/m$. Consequently
$$
 \frac1m\sum_{i\in V(H)}\log\frac{a_i+\tau/m}{1+\tau}
 \le -h(1-2|E(H)|/m^2).
$$
The left side is always nonpositive. For fixed $0<\epsilon<1-p$, the graph parameter on the right is at most $p+\epsilon$ except with probability $O(1/(m\epsilon^2))+o_n(1)$ for sufficiently large $m$. Indeed for sampling with replacement the expectation is at most $p+1/m+o_n(1)$, counting repeated vertices as nonedges, and the variance is $O(1/m)$ since disjoint pairs of sample indices give independent terms. The chance of a repeat is $o_n(1)$. Taking expectations bounds the normalized log volume of every box by
$$
 \frac1n\sum_i\log(a_i+\tau/m)
 \le \log(1+\tau)
       -(1-O(1/(m\epsilon^2))-o_n(1))h(p+\epsilon).
$$
The errors are uniform in the boxes. Let $n\to\infty$, then $m\to\infty$, then $\epsilon,\tau\downarrow0$. The box count and continuity prove (4).

## Passing to posets

For the comparability graph $G$ of $P$ one has
$$
 \frac{e(P)}{n!}=|K(G)|=|S(G)|,\qquad
 |K(G)|\,|S(\overline G)|\ge1/n!.                                      \tag{5}
$$
We include the standard facts behind these identities and inequality.

The volume of order-preserving assignments $z_i\in[0,1]$ is $e(P)/n!$ by sorting the labels. The transformation of Stanley subtracts from each $z_i$ the maximum predecessor label, or zero when absent. The resulting nonnegative lengths $x_i$ sum to at most one on every chain and therefore give a point of $K(G)$. Conversely recover each label by adding its length to the maximum predecessor label in turn, giving the maximum chain sum ending there. In a linear extension order this triangular piecewise translation preserves volume. For any such lengths, the half-open intervals $[z_i-x_i,z_i)$ are disjoint on each chain. A uniform point of $[0,1]$ selects a stable set by interval membership with marginals $x_i$, proving $K(G)=S(G)$.

For a compact convex coordinatewise down-closed body $K$ with nonempty interior in the positive orthant let
$$
 K^\circ=\{y\ge0:x\cdot y\le1\text{ for every }x\in K\}.
$$
In this convention $K(G)^\circ=S(\overline G)$ since the latter is the down-closed convex hull of clique indicators. Indeed a point outside that hull can be separated by a nonnegative functional, by discarding negative coefficients using down-closedness. The volume bound $|K||K^\circ|\ge1/n!$ is the unconditional Mahler inequality of Saint-Raymond. For a short proof, maximize $\prod_i x_i$ over $K$ and put $y_i=1/(nx_i)$. First-order optimality gives $y\in K^\circ$. Write $K_i$ for the section at coordinate $i$ zero, identified with its coordinate hyperplane. This is also the projection deleting that coordinate, so $(K^\circ)_i=(K_i)^\circ$. The pyramids from $x$ to the sections $K_i$ have disjoint interiors and lie in $K$, and likewise for $y,K^\circ$. By Cauchy–Schwarz and induction starting with intervals,
$$
 |K||K^\circ|\ge
 \frac1{n^2}\left(\sum_i\sqrt{x_i y_i |K_i| |(K_i)^\circ|}\right)^2
 \ge \frac1{n!}.
$$
This proves (5).

In particular (4) and polarity address the question on arbitrary graphs immediately after Conjecture 13 of McDiarmid, Penman and Iliopoulos. For every graph sequence with edge density tending to $0<\delta<1$, we obtain
$$
 \limsup |K(G_n)|^{1/n}\le e^{-h(1-\delta)},\qquad
 \liminf (n!\,|K(G_n)|)^{1/n}\ge e^{h(\delta)} .
$$
For the lower bound apply (4) to the complement, since $S(\overline G)\subseteq K(\overline G)$ and $K(G)^\circ=S(\overline G)$ for all graphs. Both bounds are sharp by the comparability graph examples below, taking the limiting probability masses directly. The same extremal rates hold for $S(G_n)$, by the upper inclusion and $S(G)^\circ=K(\overline G)$, and the same examples.

For the upper poset extremum use (4) with $p=1-\delta$ on $G$. For the lower extremum use it with $p=\delta$ on $\overline G$ and then (5). These yield the desired upper and lower bounds on the respective rates.

To attain the upper rate, take the probability masses of (1) at fixed $0<x<1-\delta$, round their multiples by $n$ to integers $n_i$ summing to $n$, and use successive antichain layers of those sizes with all comparisons between layers. The comparable-pair density tends to $1-x>\delta$ and the number of linear extensions is $\prod_i n_i!$. Stirling gives the normalized rate $e^{-h(x)}$. Let $x\uparrow1-\delta$. For the lower rate use disjoint chains with the analogous sizes at $0<x<\delta$. Their comparable-pair density tends to $x$ and the count is $n!/\prod_i n_i!$. Let $x\uparrow\delta$ for the claimed lower rate.

In particular $h(p)=-\log p$ exactly when $1/p$ is integral by equality in Jensen. Thus Conjecture 13(a) holds, and the expression in Conjecture 12(a) holds at the balanced antichain example's density $1-1/k$, but at its printed density $1/k$ only for $k=2$.

In the separate regime of a linear number of comparisons see [the Fishburn–Trotter problem](p6c-fishburn-trotter.md).

## Prior work and what is new

*(Added in the verification campaign.)*

- **Source.** C. McDiarmid, D. Penman and V. Iliopoulos, [Linear extensions and comparable pairs in partial orders](https://doi.org/10.1007/s11083-017-9439-y), *Order* 35 (2018) 403–420, [arXiv:1603.02901](https://arxiv.org/abs/1603.02901). Their Theorem 1 gives only constants $c_1(\delta)<(f^+(n,\delta)/n!)^{1/n}<c_2(\delta)$ and $c_3(\delta)<f^-(n,\delta)^{1/n}<c_4(\delta)$. §7 of v3 (p. 18) asks whether the $c_i(\delta)$ can be improved, states Conjectures 12 and 13 for $\delta=1/k$, and suggests studying clique-polytope volumes for other graph classes. The parameter slip in 12(a) is described in [PRIOR.md](supporting/extensions/PRIOR.md).
- **Scalar inequality (1).** That the minimum Shannon entropy at a given index of coincidence (collision probability) is attained by $k$ equal masses and one smaller mass, i.e. a mixture of the uniform distributions on $k$ and $k+1$ points, is due to P. Harremoës and F. Topsøe, [Inequalities between entropy and index of coincidence derived from information diagrams](https://doi.org/10.1109/18.959272), *IEEE Trans. Inf. Theory* 47 (2001) 2944–2960; it is restated as Theorem 1 of P. Harremoës, [Joint range of Rényi entropies](https://arxiv.org/abs/0904.2477) (arXiv v1, 2009; Kybernetika). The proof of (1) given here is a short self-contained one.
- **Volume identities (5).** $e(P)/n!=|K(G)|=|S(G)|$ for the comparability graph is Stanley's chain-polytope theorem, R. P. Stanley, [Two poset polytopes](https://doi.org/10.1007/BF02187680), *Discrete Comput. Geom.* 1 (1986) 9–23. The inequality $|K||K^\circ|\ge1/n!$ for anti-blocking bodies is J. Saint-Raymond, *Sur le volume des corps convexes symétriques*, Séminaire d'Initiation à l'Analyse (1980/81); it is stated as Theorem 4.1 of S. Artstein-Avidan, S. Sadovsky and R. Sanyal, [Geometric inequalities for anti-blocking bodies](https://arxiv.org/abs/2008.10394). The same combination (Stanley's chain polytope, the anti-blocking dual of a stable set polytope, and Saint-Raymond's inequality) is the geometric proof of Sidorenko's inequality $e(P)e(\bar P)\ge n!$ by B. Bollobás, G. Brightwell and A. Sidorenko, [Geometrical techniques for estimating numbers of linear extensions](https://doi.org/10.1006/eujc.1999.0299), *European J. Combin.* 20 (1999) 329–335, as presented in §6 of Artstein-Avidan, Sadovsky and Sanyal.
- **Containers.** The hypergraph container method is due to J. Balogh, R. Morris and W. Samotij, [arXiv:1204.6530](https://arxiv.org/abs/1204.6530), and D. Saxton and A. Thomason, [arXiv:1204.6595](https://arxiv.org/abs/1204.6595). Only a weak dense version is needed, and it is proved directly above.
- **What is new here.** No earlier work determining these limits was found (searches recorded in the [review report](../../review/reports/r012.md)). The new steps are the mixture inequality (2), its application to a random tight clique, which gives the sharp edge-density bound $-\frac1n\sum_i\log x_i\ge h(1-2|E(G)|/n^2)$ on $K(G)$ for every graph, and the conversion of this pointwise bound into the volume bound (4) by quantized clique hypergraphs, containers and sampling of bounded induced subgraphs. Together with the known identities (5) these give both exponential rates at every fixed interior density, confirm Conjecture 13(a), and evaluate the rate in Conjecture 12(a).

## Reproducibility

No computation is used in the proof (computation role: none). The proof is entirely analytic and nothing needs to be replayed.
