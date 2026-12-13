# A local criterion with a finite set of sources

Let $G$ be a connected finite or infinite simple graph with at least two vertices and degrees $1\le d_v\le D$, where $D\ge2$. Assume nonnegative Ollivier–Ricci curvature for the half-lazy walk $P=(I+Q)/2$, where $Q$ is simple random walk. Write $\pi(v)=d_v$.

The small-boundary argument in [Local exceptions](../local.md) can use neighborhoods of a finite set instead of balls. The size of this set may grow with the scale. This is useful when triangles run across a region and an entire cross section can be used as the initial set.

## Proposition

Suppose some fixed $0<\alpha\le1$ has the following property. For every $o$ and integer $R\ge1$ with $B(o,R)\ne V$, there is a nonempty finite set $F$ for which
$$
 A_0=\{v:f(v)\le\lfloor\alpha R\rfloor\}\subseteq B(o,R),
 \qquad f(v)=d(v,F).
$$
Orient each edge of $A_0$ across distinct levels from lower to higher. Call the incoming neighbors parents and the outgoing ones children. Write $p_v$ for the number of parents, $C(v)$ for the set of children and $P_-(T)$ for the union of the parent sets of members of $T$.

Require the following inequality for each arrow $x\to y$ and each $T\subseteq C(y)$, allowing $T=\varnothing$:
$$
 \frac{|T|-p_y}{d_y}
 \le \frac{1+|(C(x)\cap P_-(T))\setminus\{y\}|-p_x}{d_x}. \tag{1}
$$
Then the simple and half-lazy walks both satisfy the pointwise second-moment bound $C(D,\alpha)n$ for all starts and all times.

The denominators in (1) are full graph degrees. Once the levels are known, checking an arrow uses only its two-step neighborhood and at most $2^D$ choices. There is no bound on $|F|$ other than the stated containment.

## Proof

A set $U\subseteq A_0$ is hereditary if it contains all parents of its elements. For such a set write
$$
 s_U(v)=\frac{|C(v)\cap U|-p_v}{d_v},\qquad v\in U.
$$
Condition (1) is equivalent to $s_U(x)\ge s_U(y)$ for every hereditary $U$ containing the arrow. Indeed, given $U$, take $T=C(y)\cap U$. Every vertex in $(C(x)\cap P_-(T))\cup\{y\}$ belongs to $U$, giving the desired comparison. Conversely, for a given $T$, use the hereditary closure of $T\cup\{y\}$. This set contains exactly the listed children of $x$ and exactly $T$ among the children of $y$.

We may now use [Sections 2–4 of the main proof](../pointwise-diffusion.md) on $A_0$. Here are the details that change for multiple sources.

* The only vertices with no parent are those of $F$, and all their levels equal zero. Every other vertex has all its parents in $A_0$. Hence $p_v/d_v\ge 1/D$ for all positive levels, and the incoming flux at level zero is zero.
* The deletion in the descendant count starts at a single vertex and does not use a unique global root. The same count and the same finite bound $L=L(D)$ on depth hold starting the threshold iteration with $A_0$. In the exponential growth contradiction the first generation has at least one incoming edge, even if its predecessor belongs to $F$.
* Every nonempty hereditary $U$ meets $F$. For integers $1\le r<4$, each vertex in $U$ of level at most $2r$ has a path of at most six steps to $U\cap F$. Thus the total degree measure of these vertices is at most $D\sum_{i=0}^6 D^i\,|U\cap F|$. The degree measure at levels at most $r$ is at least $|U\cap F|$. This gives the same uniform small-radius estimate.
* In the recurrence use $p_v/d_v$ for the incoming probability. Its preservation of order uses exactly the comparison just proved. The cancellation across consecutive layers and the induction on depth are unchanged, since they use the positive-level lower bound on incoming probabilities and the zero initial flux.

Consequently, for each positive integer $s$ with $2s\le\lfloor\alpha R\rfloor$,
$$
 \pi(\{f\le 2s\})\le J_L\,\pi(\{f\le s\}),
$$
where $J_L$ depends only on $D$. Take $s=\lfloor\alpha R/2\rfloor$ when $\alpha R\ge4$. Each edge crosses at most one integer level boundary, since $f$ is 1-Lipschitz. Summing boundaries of $\{f\le j\}$ for $s\le j<2s$ gives a nonempty subset of $B(o,R)$ of boundary-to-volume ratio at most $J_L/s\le4J_L/(\alpha R)$. For smaller radii use $\{o\}$ and for $B(o,R)=V$ use the whole graph. The discrete telescoping estimate (1) and Section 3 of [Local exceptions](../local.md) give the proposition.

## A sufficient curvature test

For the proposed source set it suffices to check only arrows $x\to y$ and only common neighbors that are level with $y$. Concretely, it suffices that
$$
 2\big(1-W_1(P_x,P_y)\big)
 \ge\sum_{z\in N(x)\cap N(y),\ f(z)=f(y)}
                   \min\{1/d_x,1/d_y\}.
$$
The argument of the [triangle-edge criterion](../extensions.md) applies verbatim because $f=d(\cdot,F)$ is 1-Lipschitz and rises by one on the arrows. In particular horizontal edges need no extra curvature. This last test can be stronger than (1), which uses the actual incidences between consecutive levels.

## A way to check (1) and an example

If for each arrow $x\to y$ the **nonlazy** one-step laws $Q_x,Q_y$ admit a coupling at distance at most one, then (1) follows. In that coupling every step from $x$ to a parent must be paired with a parent of $y$. Every step from $y$ to a vertex in $T$ must be paired with a child of $x$ belonging to $P_-(T)$. Comparing these two probabilities gives (1). This check only involves arrows.

For example, let $G$ be the Cartesian product of the triangular lattice and any fixed finite connected regular graph $H$ with nonnegative half-lazy Ollivier curvature. Realize the lattice on $\mathbb Z^2$ with generators $\pm e_1,\pm e_2,\pm(e_1+e_2)$. The product has nonnegative curvature by mixing the two coordinate-wise lazy kernels in proportion to the factor degrees. Every lattice-direction edge has zero curvature, since translation gives the upper transport bound and a signed coordinate function attaining an increment of one gives the lower bound. Every such edge belongs to a triangle. Thus every ball of positive integer radius contains an exceptional edge as defined in [Local exceptions](../local.md).

For $o=(a,h)$ and $R\ge2\operatorname{diam}(H)$, take $F=\{a\}\times V(H)$ and $\alpha=1/(2+2\operatorname{diam}(H))$. The required tube is contained in $B(o,R)$, all arrows are in lattice directions and the matching is simply translation. At smaller radii take $F=\{o\}$, for which the tube has radius zero. This proves the criterion even with exceptional edges throughout the graph. The Petersen graph can serve as $H$ if one also wants to exclude a graph-wide auxiliary coupling with positive weights on every edge and self-loop. The argument in [the final section on couplings](../extensions.md) applies at a fixed lattice coordinate.
