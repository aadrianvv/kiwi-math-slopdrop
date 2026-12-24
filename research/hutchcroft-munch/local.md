# Pointwise diffusion with localized exceptions

Let $G$ be a connected simple undirected graph of maximum degree at most $D$, finite or infinite. Write $Q$ for simple random walk, $P=(I+Q)/2$ for the half-lazy walk, $d$ for graph distance and $\pi(v)=\deg(v)$. Assume that
$$
\kappa(x,y)=1-W_1(P(x,\cdot),P(y,\cdot))\ge0
$$
on every edge. A singleton has zero displacement, so assume at least two vertices and enlarge $D$ to an integer at least two. All balls are closed.

Call an edge $xy$ **exceptional** if it fails the [curvature condition on triangle edges](extensions.md), meaning that
$$
2\kappa(x,y)<\sum_{z\in N(x)\cap N(y)}
                 \min\{Q(x,z),Q(y,z)\}.
$$
Every exceptional edge lies in a triangle. Nonnegative curvature is still required on these edges.

**Proposition.** Suppose some fixed $0<\alpha\le1$ has the following property. For every vertex $o$ and integer $R\ge1$, either $B(o,R)=V$ or there is a ball
$$
B(x,\lfloor\alpha R\rfloor)\subseteq B(o,R)
$$
containing no exceptional edge with both endpoints in that ball. Then the half-lazy walk $X$ and the simple walk $Y$ satisfy
$$
\max\{\mathbb E_o d(o,X_n)^2,\ \mathbb E_o d(o,Y_n)^2\}
\le C(D,\alpha)n
$$
at every starting vertex $o$ and every integer $n\ge0$. In particular the conclusion holds if there are at most $m$ exceptional edges in the whole graph, with a constant depending only on $D,m$.

## 1. An estimate from any subset of a ball

For a nonempty finite set $A$, let $\partial_E A$ consist of all edges with exactly one endpoint in $A$, including edges leading outside the ambient ball. For every $A\subseteq B(o,R)$ of this kind,
$$
\mathbb E_o d(o,X_n)\le 2R+\frac{n|\partial_E A|}{2\pi(A)}. \tag{1}
$$

To see this, set $f(v)=d(o,v)$. By coupling adjacent lazy steps and summing along shortest paths, $P$ preserves the class of 1-Lipschitz functions. For every $i\ge0$, reversibility cancels the internal edges in the following sum:
$$
\sum_{v\in A}\pi(v)(P-I)P^i f(v)
=\frac12\sum_{\substack{v\in A,\ w\notin A\\ v\sim w}}
          \big(P^i f(w)-P^i f(v)\big)
\le \frac12|\partial_E A|.
$$
Sum over $0\le i<n$. On $A$ one has $f\le R$ and $P^n f\ge P^n f(o)-R$, which gives (1). In particular there is no requirement on the fraction of $B(o,R)$ occupied by $A$.

## 2. A local doubling estimate supplies the subset

For each positive integer $s$ such that $B(x,2s)$ contains no exceptional edge with both endpoints in it, we have
$$
\pi(B(x,2s))\le J_L\,\pi(B(x,s)), \tag{2}
$$
where $J_L$ depends only on $D$. Here is the localization of [Sections 1–4 of the main proof](pointwise-diffusion.md). Root the graph at $x$ and take $A_0=B(x,2s)$. This set contains all shortest paths from the root to each of its vertices. Restrict the argument to hereditary sets $A\subseteq A_0$, keeping the original transition probabilities, degrees and distances everywhere.

For the comparison in Lemma 1, every outward edge $u\to v$ ending in $A$ has both endpoints in $A_0$. An excluded neighbor $z$ of $v$ at the same distance from $x$ that is also a child of $u$ can be added to the enlargement in that lemma at cost $Q(u,z)$, or omitted at cost $Q(v,z)$. Make the cheaper choice for each such neighbor. All other horizontal neighbors of $v$ can be included at no cost. Adding the ancestors of included vertices adds no further children of $u$, since these ancestors are at lower levels. The curvature comparison on $uv$ has surplus $2\kappa(u,v)$, enough for the total cost. This proves the drift monotonicity on all the required edges, as in [the triangle-edge criterion](extensions.md).

The deletion in Lemma 2 stays inside $A_0$. In Lemma 3 start the iteration with $A_0$ in place of $V$ and use Lemma 2 with $A=A_0$ for the same bound on depth. The recurrence and all superlevel sets in Sections 3–4 stay inside the hereditary set being considered. The resulting comparison for $A_0$ at radius $s$ is precisely (2). No curvature assumption on a graph obtained by cutting off the ball is used.

Now let $R\ge1$ be an integer. If $B(o,R)=V$, take $A=V$. For a proper ball with $\alpha R<4$, take $A=\{o\}$. In the remaining case choose the ball in the proposition and set $s=\lfloor\alpha R/2\rfloor\ge\alpha R/4$. Each edge crosses at most one of the concentric boundaries at integer radii $s,\ldots,2s-1$, and every crossing edge has both endpoints in $B(x,2s)$. Thus
$$
\sum_{j=s}^{2s-1}|\partial_E B(x,j)|
\le \pi(B(x,2s))\le J_L\pi(B(x,s)).
$$
For some $j$ in this interval, $A=B(x,j)\subseteq B(o,R)$ has boundary ratio at most $J_L/s$. In all three cases we have found a nonempty $A$ with
$$
\frac{|\partial_E A|}{\pi(A)}\le\frac{K}{R},
\qquad K=4J_L/\alpha.
$$

## 3. Second moments

For $n\ge1$, take $R=\lceil\sqrt n\rceil$ in (1). This gives $\mathbb E_o d(o,X_n)\le(4+K/2)\sqrt n$. The martingale $P^{n-i}f(X_i)$ has conditional variance per step at most $1/2$, since $P^{n-i}f$ is 1-Lipschitz and the walk holds with probability $1/2$. Consequently
$$
\mathbb E_o d(o,X_n)^2\le C_0 n,\qquad C_0=(4+K/2)^2+1/2.
$$
For an independent $N\sim\operatorname{Binomial}(2n,1/2)$, the simple walk at time $N$ has the law of $X_{2n}$. As $d(Y_n,Y_N)\le |N-n|$ and $\mathbb E(N-n)^2=n/2$, the triangle inequality in $L^2$ gives the proposition with $C(D,\alpha)=(\sqrt{2C_0}+1/\sqrt2)^2$.

## 4. Finitely many exceptional edges

If there are at most $m$ exceptional edges, take $\alpha=1/(4(m+1))$. Suppose $B(o,R)\ne V$ and put $r=\lfloor\alpha R\rfloor$. The case $r=0$ is immediate. Otherwise take a shortest path $v_0=o,v_1,\ldots,v_R$ and the $m+1$ centers
$$
v_{r+j(2r+1)},\qquad 0\le j\le m.
$$
Their radius-$r$ balls are pairwise disjoint because subpaths are shortest paths. They lie in $B(o,R)$ since $(2m+2)r+m\le R/2+m\le R$ when $r\ge1$. At most $m$ of these balls can contain an exceptional edge with both endpoints inside. The remaining ball proves the required property. $\square$
