# A sufficient bounded-flow criterion for pointwise diffusion

**Conditional result.** The sufficient condition below holds in [some classes](coupling/short-incidences.md), but [a degree-four example](trees/seam.md) disproves it in general. Different hereditary sets may use unrelated weights. The [incidence sorting lemma](harnack/incidence.md) supplies the qualitative part of the hypothesis.

Use the simple-graph assumptions and notation of [the main draft](pointwise-diffusion.md), allowing triangles. In particular $f$ is distance from a root $o$, arrows point from a layer to the next, $\pi(v)=\deg(v)$, and a hereditary set contains all parents of all its vertices. We use the uniform polynomial growth bound $|B(v,n)|\le P_D(n)$ of [Ding, Liu and Zhou](https://arxiv.org/abs/2612.15157).

## Hypothesis

For every root and every finite hereditary set $U$, suppose one can assign **integer** weights $1\le w_U(e)\le M$ to its internal outward edges, so that
$$
s_U(v)=\frac{\sum_{v\to z,\ z\in U}w_U(v,z)-\sum_{x\to v}w_U(x,v)}{\pi(v)}
$$
is nonincreasing along outward edges in $U$. The same $M$ must work throughout.

**Proposition.** Under this hypothesis there is uniform volume doubling, and hence pointwise diffusion, with constants depending only on $D,M$.

## 1. Uniform depth without compatibility of weights

Fix one admissible choice for each $U$. For finite hereditary $A$, let
$$
T(A)=\bigcup_{\substack{U\subseteq A\\ U\ {\rm hereditary}}}\{v\in U:s_U(v)>0\}.
$$
This operation preserves heredity and inclusion, and $T(A)\subseteq A$. Every member of $T(A)$ has a child in $A$. We show $T^L(A)=\varnothing$ for some uniform $L$.

Choose $m$ with
$$
(1+1/(MD))^{m-1}>MD P_D(m).
$$

Fix $v\in T(A)$ and one witness $U$ giving $s_U(v)>0$. Every ancestor of $v$ belongs to $U$ and has strictly positive drift there. From any ancestor $x$ at least $m$ layers below $v$ there is an outward path in $A$ of length at most $m$ that leaves the ancestors of $v$.

Indeed, otherwise all vertices reachable from $x$ within $m$ outward steps in $A$ are ancestors of $v$, and we may use the **single** weighting of $U$. For each generation let $W_i$ be the sum of incoming weights at its distinct vertices, including incoming edges from outside the preceding generation. Each reached vertex before generation $m$ has outgoing weight at least its incoming weight plus one by integrality. All these outgoing edges in $U$ lead to reached vertices. Hence $W_1\ge1$ and $W_{i+1}\ge (1+1/(MD))W_i$. This contradicts $W_m\le MD P_D(m)$.

Now choose a multiple $n$ of $m$ so large that
$$
P_D(n)(1-D^{-m})^{n/m}<1.
$$
There can be no $x\in T(A)$ for which all vertices in $A\cap B(x,n)$ belong to $T(A)$. Otherwise walk outward from $x$ for $n$ steps, picking a child in $A$ uniformly each time. This walk never gets stuck by the child property. Fix any possible endpoint $v$. At each block of $m$ steps starting at an ancestor of $v$, the path just constructed has probability at least $D^{-m}$ of being followed up to its exit. Once outside the ancestors it is impossible to return. Thus the endpoint has probability at most $(1-D^{-m})^{n/m}$. Summing over the at most $P_D(n)$ possible endpoints is a contradiction.

Finally, if $x\in T^L(A)$, each of the $L$ successive applications must delete at least one vertex in $B(x,n)$. These deleted vertices are all distinct, so $L>P_D(n)$ is impossible. This proves uniform depth.

## 2. A continuous recursion

Let $A$ be finite hereditary. Extend each $s_U$ by zero outside $U$. On the compact convex set of $[0,1]$-valued functions $g$ on $A$ nonincreasing along the arrows, define
$$
U_t=\{v:g(v)>t\},\qquad F(g)=\int_0^1 s_{U_t}\,dt.
$$
This map is continuous. Changing $g$ to $g'$ changes $U_t$ only for a set of $t$ of measure at most $\sum_A|g-g'|$, and $|s_U|\le M$.

Take $r\ge4$ integral, $\varepsilon=1/r$, and $\lambda=1/(M+1)$. The map
$$
g\longmapsto\min\{1,\ g+\lambda(F(g)+\varepsilon(1-g))\}
$$
preserves the compact convex set. Indeed $(1-\lambda\varepsilon)\mathbf1_U+\lambda s_U$ is nonnegative, vanishes off $U$ and is nonincreasing along the arrows. Integrate and then add the constant and clip. Brouwer's theorem gives a fixed point. Thus $b=F(g)+\varepsilon(1-g)$ is nonnegative and vanishes wherever $g<1$. If $b(v)>0$, then $g(v)=1$ and some $U_t$ witnesses $v\in T(A)$. On any edge ending at such a vertex both endpoint values of $g$ are one, so integration gives the drift comparison for $b$. Hence its positive superlevel sets are hereditary subsets of $T(A)$.

## 3. Doubling

Put $V_j=\pi(A\cap S_j)$ and $B_j=\sum_{A\cap S_j}\pi b$. Let $E_j$ be the integral over $0\le t\le1$ of the total weight entering layer $j$ in $U_t$. Cancellation along edges gives
$$
B_j=E_{j+1}-E_j+\varepsilon\sum_{A\cap S_j}\pi(1-g).
$$
Here $E_0=0$, $E_j\le M V_j$, and $E_j\ge D^{-1}\sum_{A\cap S_j}\pi g$ for $j\ge1$ since every nonroot vertex has an incoming edge in each set containing it. Thus
$$
\varepsilon V_j+E_{j+1}\le B_j+(1+D\varepsilon)E_j\qquad (j\ge1).
$$

Induct on the least $k$ with $T^k(A)=\varnothing$. Write $W=\pi(A\cap B(o,r))$. Choose $s\in[\lceil r/2\rceil,r]$ with $E_s\le 2MW/r$, so $\sum_{j<s}B_j\le(2M+1)W/r$. If $C_{k-1}$ bounds doubling through depth $k-1$, apply it three times to each positive superlevel set of $b$, using $8(s-1)\ge2r$. Integration gives
$$
\sum_{j\le2r} B_j\le C_{k-1}^3(2M+1)W/r.
$$
Weight the preceding inequality for $V_j$ by $(1+D/r)^{-(j-s+1)}$ and sum from $s$ through $2r$. Telescoping gives
$$
\pi(A\cap B(o,2r))\le [1+e^{2D}(2M+(2M+1)C_{k-1}^3)]W.
$$
Small radii follow from the degree bound since a nonempty hereditary set contains the root. Depth zero is the empty set. This proves the induction. Take $A=B(o,2r)$, use the uniform depth bound, and finish as in Sections 4–5 of the main draft.

**Limitation.** The incidence sorting lemma yields integral monotone drift with $w_U=1+a_U$. The [staircase example](trees/seam.md) shows that even the best possible choice of weights can require an arbitrarily high cap for fixed degree. The obstruction comes from demanding relative doubling on every hereditary set in the induction. The original question concerns ambient balls.
