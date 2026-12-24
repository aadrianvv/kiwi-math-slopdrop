# Equality and explicit deficits

Under the hypotheses and notation of the [main proof](PROOF.md), write $M=n/2$, $u=1+z$, $B=2u^d-1$ and $E=B^{M/d}-F_\varnothing$. Consider $0\le t\le M$. Equality in the coefficient of degree $t$ holds

* for every graph if $t\le2$;
* exactly for triangle-free graphs if $t=3$;
* exactly for disjoint unions of copies of $K_{d,d}$ if $t\ge4$.

In fact, when $M\ge d+3$, the following two explicit estimates hold simultaneously. Let $\mathcal T$ be the number of triangles and let
\[
 L=\sum_{(v,w):\,v\ne w,\ vw\notin E(G)}e(G[N(\{v,w\})])
\]
use ordered independent pairs. Then
\[
 E''\succeq \frac{6\mathcal T}d(u^{M-2}-u^{M-2-d}),
 \qquad E'''\succeq\frac{2L}d(u^{M-3}-u^{M-3-d}).
\]
Here the letter $E$ alone means the deficit polynomial, not the edge set $E(G)$.

To verify this, for $m\ge d$ and $-d\le x\le m$ define the nonnegative coefficientwise deficit $D_S=H_m(x)-F_S$, using the linear extension at negative arguments. For $m>d$ and $x\ge0$, retain the excess mean in the chord bound (6) of the main proof:
\[
 D'_S\succeq\sum_{v\in R}D_{S\cup\{v\}}
 +\frac{2e(G[N(S)])}d\,(u^{m-1}-u^{m-1-d}).
\]
Indeed when $x<m$ the difference $H_{m-1}(x)-H_{m-1}(x-d)$ dominates $Q_{m-1,1}$ since no slope is smaller than $Q_{m-1,1}/d$. When $x=m$ the edge count in $N(S)$ is zero, so no evaluation of the envelope beyond its domain is needed.

For $M\ge d+3$ with $d\mid M$, we have $M\ge2d$. Every state at distance at most two from the root has $x\ge M-2d\ge0$. Apply the displayed estimate at depths zero and one to get the first inequality, since summing the edges in singleton neighborhoods counts each triangle three times. For the second, discard the nonnegative error terms at depths zero and one, then apply the estimate at depth two. Differentiation preserves coefficientwise comparison. Both polynomial differences have positive coefficients in every positive degree through their respective upper degrees.

For $t=3$, inclusion-exclusion gives $i_3=\binom n3-|E(G)|(n-2)+n\binom d2-\mathcal T$. The lower degrees are immediate. For $t\ge4$, a triangle gives strictness by the first bound. Any connected triangle-free graph which is not complete bipartite contains an induced four-vertex path: otherwise every shortest path has length at most two, and for any vertex $v$ the set $N(v)$ is independent. Vertices at distance two from $v$ are adjacent to all of $N(v)$, since a missing adjacency gives an induced four-vertex path through $v$. They must then be independent by triangle-freeness. This proves the complete-bipartite assertion. The two endpoints of an induced four-vertex path form an independent pair with an edge inside its neighborhood. Hence $L>0$ whenever a triangle-free $d$-regular graph has any component other than $K_{d,d}$. This gives the asserted strictness.

It remains only to handle $M<d+3$ when $t\ge4$. Degree one is automatic. If $M=d$, triangle-free regularity forces $K_{d,d}$ by the equality case of Mantel's theorem; if there is a triangle choose one vertex $v$ of it. For $S=\{v\}$ we have $r=m=d-1$ and $e(G[R])=e(G[N(v)])>0$, so $F_S$ is strictly below $u^{d-1}$ at all degrees $2,\ldots,d-1$. At every singleton the trivial bound is $u^{d-1}$, so summing as in (1) gives strictness. The only remaining case is $d=2$, $M=4$: the possible cycle lengths are $4+4$, $8$, or $3+5$. They give respectively $4,2,0$ independent sets of size four.


For all sufficiently large graph orders at fixed $d$, strictness in degrees $4\le t\le n/2$ is already in [Davies, Jenssen and Perkins, Theorem 3](https://arxiv.org/pdf/2004.06695v2#page=2). The comparison here covers every admissible order and quantifies the deficit using triangles and independent-pair neighborhoods.
