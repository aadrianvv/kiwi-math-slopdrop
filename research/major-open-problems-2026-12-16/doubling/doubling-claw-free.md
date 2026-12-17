# Claw-free graphs: uniform sphere bound from active radial components

Independently proof-checked research draft, 17 December 2026. Extends the midpoint-transport idea of the line-graph note; the graph need not be a line graph. Priority remains provisional.

**Theorem.** Let $G$ be a connected claw-free simple graph of maximum degree at most $D$, finite or infinite. Assume nonnegative Ollivier curvature on every edge for the half-lazy simple random walk, or for simple random walk with any one fixed idleness $0\le\alpha<1$. For $D\ge2$ every sphere has size at most
\[
 W=D^{D(2D+3)+5}.
\]
Thus $G$ has linear upper growth and counting-measure doubling with constants depending only on $D$. Claw-free means that no vertex has three pairwise nonadjacent neighbors. The cases $D\le1$ are immediate. We may assume $G$ has at least two vertices.

## 1. Active layers and the shifted height

Fix a root $o$ and a nonempty sphere of integer radius $r\ge7$; smaller radii are immediate by the degree bound. Put $l(x)=d(o,x)$. Call a vertex active if it lies on some rooted geodesic of length $r$, and let $A_i$ be the active vertices of level $i$. Every active vertex at positive level has an active parent, and every active vertex before level $r$ has an active child. All parents of an active vertex are active, by concatenation of a shortest path with the remaining geodesic. Throughout the proof a parent is a neighbor one level below, a child a neighbor one level above.

Set
\[
 h(x)=l(x)-\tfrac12\mathbf1_{\{x\ \mathrm{inactive}\}}.
\]
This is 1-Lipschitz: on a radial edge the higher endpoint cannot be active if the lower one is inactive. For the transition law $Q_v$ let $\delta(v)=\sum_x Q_v(x)h(x)-h(v)$. On an active radial edge $v\to w$ (increasing levels), nonnegative curvature gives an optimal coupling $\pi$ of $Q_v,Q_w$ with
\[
 1+\delta(w)-\delta(v)
 =\sum_{x,y}\pi(x,y)(h(y)-h(x))
 \le\sum_{x,y}\pi(x,y)d(x,y)\le1.
\]
Thus drifts are nonincreasing, and equality of drifts forces
\[
 h(y)-h(x)=d(x,y) \tag{1}
\]
on every positive-mass pair. Call such a step flat. On a flat step every active source or target is paired only with active sites, since an integer and a half-integer cannot differ by a graph distance. The drift at degree $M$ is $(1-\alpha)a/(2M)$ with integer $|a|\le2M$. Therefore on every active increasing path there are at most $N-1$ strict steps, with
\[
 N=\sum_{M=1}^D(4M+1)=D(2D+3).
\]

## 2. The two sides of each interior radial component are cliques

For $2\le i\le r-3$ let $\mathcal J_i$ be the components of the bipartite graph of the edges from $A_i$ to $A_{i+1}$ (no same-level edges). Each vertex on either side has at least one such edge. The two sides of any component are cliques **in $G$**, though the radial bipartite link itself need not be complete.

Indeed active children of a vertex with a parent form a clique: otherwise two nonadjacent children and a parent give a claw. Dually, active parents of a vertex with a child form a clique. It remains to prove that sharing a common neighbor across the link propagates adjacency along arbitrary even link paths. We give a direct shortest-path argument, rather than assuming transitivity of adjacency.

Take two lower-side vertices joined by a shortest alternating path $x_0,b_1,x_1,\ldots,b_s,x_s$ inside the bipartite link. Consecutive lower vertices are adjacent in $G$ by the common-child clique observation. If $s\ge2$, the first three lower vertices $x_0,x_1,x_2$ have $x_0$ nonadjacent to $b_2$ and $x_2$ nonadjacent to $b_1$, by shortestness. At $x_1$ take any active parent $p_1$ of $x_1$. The three neighbors of $x_1$ given by $x_0,b_2,p_1$ force $p_1$ adjacent to $x_0$, since $b_2,p_1$ differ by two layers and $b_2,x_0$ are nonadjacent. Likewise $x_2,b_1,p_1$ force $p_1$ adjacent to $x_2$. Since all such parents have their own parent, $x_0,x_2$ are adjacent. More generally, for each $1\le j<s$, all active parents of $x_j$ are adjacent to $x_{j-1}$ and $x_{j+1}$. In particular any fixed active parent of $x_1$ is also a parent of $x_2$, hence of $x_3$ by the same assertion at $x_2$, and so on through $x_s$. This forces $x_0,x_s$ adjacent. The case $s=1$ was immediate. This proves the lower-side clique assertion; the upper-side assertion follows by reversing parents and children in the same argument. The margins $2\le i\le r-3$ ensure every needed predecessor has a predecessor, and dually every needed successor has a successor. Thus each side has size at most $D$, since its members also have a neighbor on the other side.

For $3\le i\le r-3$, each $v\in A_i$ now determines an incoming component $I(v)\in\mathcal J_{i-1}$ and outgoing component $O(v)\in\mathcal J_i$. Two adjacent active vertices in this same layer share at least one of these labels: take an active parent and an active child of one; the other must be adjacent to at least one of them to avoid a claw.

## 3. Component paths lift despite missing radial incidences

Make a directed layered graph whose vertices are the sets $\mathcal J_2,\ldots,\mathcal J_{r-3}$, with one arc $I(v)\to O(v)$ for every $v\in A_i$, $3\le i\le r-3$, suppressing duplicate arcs. The in- and out-degrees, where defined between consecutive layers, are between $1$ and $D$. Write $\operatorname{In}(J),\operatorname{Out}(J)$ for the sets of preceding and following components.

Every path $J_2\to J_3\to\cdots\to J_{r-3}$ in this abstract graph lifts to an actual increasing active path. To see this, if $J_i$ has at least two successors, any two vertices $w,w'$ on its right side with different outgoing labels are adjacent and have disjoint active child sets. At $w$ take an active child $t$ and an active parent $p$. The neighbors $t,p,w'$ cannot form a claw, so $p$ is adjacent to $w'$. By symmetry the two active parent sets are identical. Comparing also through a vertex of different label shows that all right-side vertices have the same active parent set; thus this bipartite component is complete. If instead $J_i$ has just one successor, every right-side vertex leads to that successor.

Start with any $v_2$ on the left side of $J_2$. Given a chosen $v_i$ on the left side of $J_i$, if the link has multiple successors we can take any of its right-side vertices representing $J_i\to J_{i+1}$ by completeness, while for a single successor we may take any active child of $v_i$. This produces $v_2,\ldots,v_{r-3}$ with $O(v_i)=J_i$ where defined and $I(v_{i+1})=J_i$. Extend at both ends to a rooted length-$r$ geodesic by activity. No transport assertion is made on a missing radial edge.

## 4. Flat steps give equality of neighbor sets shifted by two

For this lifted path, take $3\le i\le r-4$, write $v=v_i$, $w=v_{i+1}$, and suppose the actual step $v\to w$ is flat. We claim
\[
 \operatorname{Out}(J_{i-1})=\operatorname{In}(J_{i+1}). \tag{2}
\]
Both sets contain $J_i$. Take $K\ne J_i$ in $\operatorname{Out}(J_{i-1})$ and a representing $u\in A_i$ with $I(u)=J_{i-1}$ and $O(u)=K$. The right-side clique makes $u\ne v$ a neighbor of $v$, hence a positive-mass source even when $\alpha=0$. By (1) a target receiving its mass is active and has height $i,i+1$ or $i+2$.

* Height $i$ would force the identical vertex $u$ adjacent to $w$, contradicting its outgoing label.
* At height $i+1$ the target $y$ must be adjacent to $u$, so $I(y)=K$. It is not $w$. Being a same-layer neighbor of $w$, it must share $O(w)=J_{i+1}$ since the incoming labels differ. Hence $K\in\operatorname{In}(J_{i+1})$.
* At height $i+2$ the target is an active child of $w$ at distance two from $u$. The middle vertex $y$ on a shortest two-edge path is at height $i+1$ and active since its child is active. Then $I(y)=K$ and $O(y)=J_{i+1}$ by the two radial edges and the shared child with $w$.

Conversely take $K\ne J_i$ in $\operatorname{In}(J_{i+1})$ and a representing $y\in A_{i+1}$ with $I(y)=K$ and $O(y)=J_{i+1}$. The left-side clique makes $y\ne w$ a positive-mass target. A paired source must be active, at height $i-1,i$ or $i+1$. At $i+1$ it would have to equal $y$ and be adjacent to $v$, impossible by its incoming label. At $i$ it must be adjacent to $y$ and hence have outgoing label $K$; it cannot be $v$, so as a same-layer neighbor of $v$ it must have incoming label $J_{i-1}$. At $i-1$ it is an active parent of $v$ and the two-edge path to $y$ has an active middle vertex at level $i$, by heredity. That middle vertex has incoming label $J_{i-1}$ by the shared parent with $v$ and outgoing label $K$. Thus $K\in\operatorname{Out}(J_{i-1})$, proving (2).

## 5. Path counting

Over every abstract component path, choose a lift as in §3. At most $N-1$ comparisons (2) can fail, by §1 for this lift. Hence
\[
 \frac{\prod_{j=2}^{r-4}|\operatorname{Out}(J_j)|}
      {\prod_{j=3}^{r-3}|\operatorname{In}(J_j)|}
 =
 \frac{|\operatorname{Out}(J_{r-4})|}{|\operatorname{In}(J_3)|}
 \prod_{i=3}^{r-4}\frac{|\operatorname{Out}(J_{i-1})|}{|\operatorname{In}(J_{i+1})|}
 \le D^N.
\]
Starting with unit mass at each $J_2$, follow uniformly chosen successor arcs. The total forward mass of all paths is $|\mathcal J_2|$. Conversely start with unit mass at each terminal $J_{r-3}$ and follow uniformly chosen predecessors; total mass is $|\mathcal J_{r-3}|$. On each path reverse mass divided by forward mass is the displayed ratio, so $|\mathcal J_{r-3}|\le D^N|\mathcal J_2|\le D^{N+2}$. Each terminal component has at most $D$ vertices on its right side in $A_{r-2}$, each reaching at most $D^2$ vertices of $A_r$. Consequently $|S_G(o,r)|\le D^{N+5}$. For any real $s\ge0$, $|B(o,2s)|\le1+W(2\lfloor s\rfloor+1)\le2W(\lfloor s\rfloor+1)$, while the inner ball contains at least $\lfloor s\rfloor+1$ vertices unless already the whole graph. This proves doubling.

## 6. Comparison

This is a special-case result on relative volume doubling, not a claim of general polynomial growth. [Bai–Cheng–Hua](https://arxiv.org/abs/2612.08697) prove uniform polynomial growth for bounded-degree graphs of nonnegative Ollivier curvature and distinguish the general doubling question in [§6](https://arxiv.org/pdf/2612.08697#page=12). [Ding–Liu–Zhou, Theorem 2.1](https://arxiv.org/pdf/2612.15157#page=2) prove polynomial growth for weakly reversible chains under their stated hypotheses. [Bai–Cheng](https://arxiv.org/abs/2612.20944) prove doubling for infinite graphs with only finitely many triangles, allowing dependence on the diameter of the triangle locus. Here there is no restriction on the number or location of triangles, but claws are excluded. For example replace each vertex of a two-way infinite path by a clique of fixed size at least two, joining consecutive cliques completely. This graph is claw-free and has infinitely many triangles. It has nonnegative curvature by coupling corresponding neighboring clique translates for inter-clique edges and using an internal transposition for edges within one clique. In either case the automorphism sends one starting vertex to the other and moves every vertex distance at most one. Thus the finite-triangle theorem does not cover even all infinite examples here.

Line graphs of simple graphs are claw-free: of three edges meeting a fixed edge, two meet it at the same endpoint and are adjacent. Accordingly the sphere conclusion for line graphs follows too, without the positivity, regularity or girth restrictions in the local line-graph work of [Chen–Liu–Zhang, Lemmas 3.2–3.3](https://arxiv.org/pdf/2602.10396#page=9). The separate line-graph argument also gives a sphere bound on the underlying root. This proof does not classify all bounded-degree graphs of nonnegative curvature.

## 7. Interrupted active corridors

For a given $(o,r)$ it suffices to inspect the induced subgraph on $A=\bigcup_{i=0}^r A_i$, not all of $G$. Call a level exceptional if it contains the center of a claw induced in this subgraph. The curvature condition remains on the original graph, since §1 never passes to a restricted walk.

If $0\le a\le b\le r$ and $[a,b]$ contains no exceptional level, then $|A_b|\le W|A_a|$. For $b-a\le6$ this is the degree bound. Otherwise apply §§2–5 to components indexed $a+2,\ldots,b-3$, with the same global height $h$ and active set. Every claw test is at a vertex of the active subgraph in this interval or its two-layer margins. Every lifted segment still extends to a rooted geodesic because all its vertices are active and in increasing levels. The initial component count is at most $D^2|A_a|$ and the final conversion costs at most $D^3$, as before.

If $[a,b]$ contains at most $K$ exceptional levels, divide into at most $K+1$ nonexceptional runs and at most $2K$ transitions touching an exceptional level. For each transition $|A_{i+1}|\le D|A_i|$. Consequently
\[
 |A_b|\le W^{K+1}D^{2K}|A_a|=:W_K|A_a|.
\]
In particular at most $K$ vertices in $G$ which are claw centers suffice for a uniform sphere bound $W_K$, independent of their positions.

A relative form needs only annuli: suppose for all $o,t$ with $S(o,t)\ne\varnothing$ the active system for terminal radius $t$ has at most $K$ exceptional levels in $[\lceil t/4\rceil,t]$. Then for every integer $R\ge2$, each $R<t\le2R$ and $\lceil R/2\rceil\le s\le R$, we have $|S(o,t)|\le W_K|S(o,s)|$ by the preceding comparison for the $t$-active system. Summing gives $|B(o,2R)|\le(1+2W_K)|B(o,R)|$; radius one and real radii are handled by bounded degree and two successive integer doublings. This is a sufficient condition, not an assertion that curvature forces such a bound.