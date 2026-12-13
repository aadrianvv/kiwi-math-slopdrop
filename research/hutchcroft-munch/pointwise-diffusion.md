# Pointwise diffusion on triangle-free graphs of nonnegative Ollivier–Ricci curvature

**Research draft.** The proof below treats the triangle-free case of [Hutchcroft and Münch, Conjecture 5.1](https://arxiv.org/abs/2512.03968v1), restated in [Brena, Hutchcroft and Münch, Remark 1.4](https://arxiv.org/abs/2512.03968v2). The key geometric estimate is volume doubling on every set closed under taking predecessors on shortest paths. A [seven-vertex example](lit/triangle-obstruction.md) shows why the argument does not settle the conjecture for arbitrary graphs.

## Theorem

Let $G=(V,E)$ be a connected finite or infinite undirected graph of maximum degree at most $D$. Suppose the underlying simple graph has no triangles. Parallel edges and loops are allowed, with each loop contributing two to the degree. Write $Q$ for the simple random walk kernel, $P=(I+Q)/2$ for the half-lazy kernel and $d$ for graph distance. Assume that for each adjacent pair $x,y$,

$$
W_1(P(x,\cdot),P(y,\cdot))\le 1,
$$

where the transportation cost is $d$. Let $B(o,r)=\{v:d(o,v)\le r\}$ and let $\pi(v)=\deg(v)$ be the reversible degree measure. There exist finite constants $K_D,C_D$ depending only on $D$ such that at **every** root $o$,

$$
\pi(B(o,2r))\le K_D\,\pi(B(o,r)) \qquad (r>0),
$$

and if $X$ is the half-lazy walk and $Y$ the simple walk, both started at $o$,

$$
\max\left\{\mathbb E_o[d(o,X_n)^2],\ \mathbb E_o[d(o,Y_n)^2]\right\}
\le C_D n \qquad(n\ge 0).
$$

Counting measure also doubles, with constant at most $D K_D$ when $D\ge 1$. For a single isolated vertex take unit mass and the absorbing walk. Henceforth assume at least two vertices and enlarge $D$ to an integer at least two if necessary.

## 1. A monotonicity lemma for shortest paths

Fix $o$ and set $f(v)=d(o,v)$ and $S_j=\{v:f(v)=j\}$. Write $v\to w$ if $v,w$ are adjacent and $f(w)=f(v)+1$. Call $v$ a parent of $w$ and $w$ a child of $v$. A set $A$ is **hereditary** if it contains every parent of each of its vertices. Equivalently, it contains all shortest paths from the root to its vertices.

Define

$$
p(v)=\sum_{u\to v}Q(v,u),\qquad
q_A(v)=\sum_{v\to w,\ w\in A} Q(v,w),\qquad
s_A(v)=q_A(v)-p(v).
$$

Thus $s_A$ measures the outward probability into $A$ minus the inward probability. Every $v\ne o$ has at least one parent and hence $p(v)\ge 1/D$.

**Lemma 1.** If $A$ is hereditary and $x\to y$ with $y\in A$, then

$$
s_A(x)\ge s_A(y). \tag{1}
$$

**Proof.** Write $\Delta=Q-I$. The curvature assumption implies that $P$ sends 1-Lipschitz functions to 1-Lipschitz functions, by coupling across each edge and then summing along shortest paths. In particular, if $h$ is 1-Lipschitz and $h(y)-h(x)=1$, then $Ph(y)-Ph(x)\le 1$. Since $P=I+\Delta/2$, this gives $\Delta h(x)\ge\Delta h(y)$.

Enlarge $A$ to a hereditary set $Z$ by adjoining every neighbor of $y$ in $S_{f(y)}$ and all their ancestors. No child of $y$ is added, since the new vertices lie at levels at most $f(y)$. Any new child of $x$ would have to be one of the adjoined neighbors of $y$, making a triangle with $x$ and $y$. Thus $q_Z(x)=q_A(x)$ and $q_Z(y)=q_A(y)$.

The function $h=f-\mathbf 1_{V\setminus Z}$ is 1-Lipschitz. On an outward edge the indicator can only increase, and on an edge within a layer the original function $f$ is constant. Both $x,y$ lie in $Z$, so $h(y)-h(x)=1$. At each $v\in Z$,

$$
\Delta h(v)
=s_Z(v)-\sum_{w\notin Z,\ f(w)=f(v)} Q(v,w).
$$

All neighbors of $y$ at its own level belong to $Z$. Consequently

$$
s_A(x)\ge\Delta h(x)\ge\Delta h(y)=s_A(y).
$$

This proves the lemma. $\square$

Triangle-freeness enters only in this lemma. The remaining geometric argument uses (1), the degree bound and reversibility.

## 2. A finite hierarchy of hereditary sets

We first give the elementary growth estimate needed for the hierarchy. The splitting argument is adapted from [Ding, Liu and Zhou, Proposition 3.1](https://arxiv.org/abs/2612.15157).

**Lemma 2.** For $v\in A$ with $A$ hereditary, let $N_\ell(v,A)$ count vertices reached from $v$ by $\ell$ outward edges inside $A$. With $k=\lfloor D(1+s_A(v))\rfloor$,

$$
N_\ell(v,A)\le \binom{\ell+k}{k}. \tag{2}
$$

**Proof.** Induct on $\ell+k$. The case $\ell=0$ is immediate. If $v$ has no child in $A$, the count is zero for $\ell>0$. This includes $k=0$, since one child would imply $q_A(v)\ge 1/D$ and $p(v)\le 1-1/D$.

Choose a child $w\in A$. Vertices reachable through $w$ contribute at most $\binom{\ell-1+k}{k}$ by (1) and induction. For the other vertices, delete $w$ and all of its descendants from $A$. The remaining set is hereditary and still contains $v$. Its value of $q_A(v)$ has decreased by at least $1/D$, so the new integer parameter at $v$ is at most $k-1$. Every path to a remaining vertex avoids the deleted vertices. The second contribution is therefore at most $\binom{\ell+k-1}{k-1}$. Pascal's identity proves (2). $\square$

For a hereditary set $A$ define

$$
T(A)=\{v\in A:s_A(v)>0\}.
$$

By (1), $T(A)$ is hereditary. Also $A\subseteq A'$ implies $T(A)\subseteq T(A')$. Write $T^0(A)=A$ and iterate.

**Lemma 3.** There is an integer $L=L(D)$ such that $T^L(V)=\varnothing$.

**Proof.** Choose $L\ge2$ large enough that

$$
(1+1/D)^{L-1}> D\binom{L+2D}{2D}.
$$

Suppose $v\in T^L(V)$. Put $U_0=\{v\}$ and let $U_{i+1}$ consist of all children of $U_i$ that lie in $T^{L-i-1}(V)$ for $0\le i<L$. Write $W_i=\sum_{u\in U_i}\pi(u)p(u)$ for the total incoming edge multiplicity. Each $u\in U_i$ has strictly more outgoing edges into $T^{L-i-1}(V)$ than incoming edges. The counts are integers, so

$$
W_{i+1}\ge W_i+|U_i|\ge(1+1/D)W_i.
$$

In particular $W_1\ge1$, even when $v=o$. But $U_L$ is a set of descendants reached by $L$ outward edges. Lemma 2 and $k\le2D$ imply $W_L\le D\binom{L+2D}{2D}$, a contradiction. $\square$

Call the least $k$ such that $T^k(A)=\varnothing$ the depth of $A$. Every hereditary set has depth at most $L$, and every hereditary subset of $T(A)$ has strictly smaller depth than a nonempty $A$.

## 3. A bounded recurrence on a hereditary set

Fix a nonempty hereditary set $A$ and an integer radius $r\ge 4$. Put $\varepsilon=1/r$. For functions on $A$ define

$$
Fg(v)=\sum_{v\to w,\ w\in A}Q(v,w)g(w)-p(v)g(v).
$$

Starting from $g_0=0$, iterate pointwise

$$
g_{m+1}=\min\left\{1,\ g_m+\tfrac12\big(Fg_m+\varepsilon(1-g_m)\big)\right\}. \tag{3}
$$

The map is order preserving. Indeed, the coefficient of $g_m(v)$ before taking the minimum is $1-(p(v)+\varepsilon)/2\ge0$, and the other coefficients are nonnegative. It follows that $0\le g_m\le g_{m+1}\le1$. The pointwise limit $g$ satisfies (3) as a fixed point, since each vertex has finitely many neighbors.

We claim that $g$ is nonincreasing along outward edges in $A$. To show the property is preserved by (3), take any function $u$ with this property and values in $[0,1]$. Its sets $U_t=\{v\in A:u(v)>t\}$ are hereditary and

$$
u(v)=\int_0^1\mathbf 1_{U_t}(v)\,dt.
$$

For any hereditary $U\subseteq A$, the function $F\mathbf 1_U$ equals $s_U$ on $U$ and vanishes on $A\setminus U$, since a vertex outside $U$ has no child in $U$. Hence

$$
(1-\varepsilon/2)\mathbf 1_U+\tfrac12 F\mathbf 1_U
$$

is nonnegative, vanishes off $U$, and is nonincreasing along outward edges by (1). Integrating this fact for $U=U_t$, adding $\varepsilon/2$ and taking the minimum with one proves the claim by induction and passage to the limit.

Define the nonnegative function

$$
b=Fg+\varepsilon(1-g).
$$

Indeed, the fixed point gives $b(v)=0$ if $g(v)<1$ and $b(v)\ge0$ if $g(v)=1$. If $b(v)>0$, then $g(v)=1$ and

$$
0<b(v)=Fg(v)\le q_A(v)-p(v)=s_A(v).
$$

Moreover $b$ is nonincreasing along outward edges. For $x\to y$ the only case to check is $b(y)>0$. Then $g(x)=g(y)=1$, so for every $0\le t<1$ both endpoints lie in $\{g>t\}$. Integrating (1) over $t$ gives $Fg(x)\ge Fg(y)$, as required.

Thus **each set $\{b>t\}$ for $t\ge0$ is a hereditary subset of $T(A)$**. This is the step that makes induction on depth possible.

## 4. Doubling by induction on depth

We prove that there are constants $J_k\ge1$ depending only on $D,k$ such that for every hereditary $A$ of depth at most $k$ and every integer $r\ge1$,

$$
\pi(A\cap B(o,2r))\le J_k\,\pi(A\cap B(o,r)). \tag{4}
$$

Depth zero is the empty set, so take $J_0=1$. At any depth, $r<4$ is covered by the degree bound since a nonempty hereditary set contains $o$ and the numerator is at most $D\sum_{i=0}^6 D^i$.

Assume $k\ge1$, $A\ne\varnothing$, $r\ge4$ and that (4) holds at depth at most $k-1$. Use $g,b$ from Section 3 and write

$$
V_j=\sum_{v\in A\cap S_j}\pi(v),\qquad
E_j=\sum_{v\in A\cap S_j}\pi(v)p(v)g(v),\qquad
B_j=\sum_{v\in A\cap S_j}\pi(v)b(v).
$$

By reversibility, $\pi(v)Q(v,w)=\pi(w)Q(w,v)$. Every parent of a vertex in $A$ belongs to $A$, so summing the outward term of $Fg$ over layer $j$ gives exactly $E_{j+1}$. Therefore

$$
B_j=E_{j+1}-E_j+
\varepsilon\sum_{v\in A\cap S_j}\pi(v)(1-g(v)). \tag{5}
$$

We have $E_0=0$ and $0\le E_j\le V_j$. For $j\ge1$, $p(v)\ge1/D$ implies $\sum_{v\in A\cap S_j}\pi(v)g(v)\le D E_j$. Rearranging (5) now gives

$$
\varepsilon V_j+ E_{j+1}\le B_j+(1+D\varepsilon)E_j \qquad(j\ge1). \tag{6}
$$

Set $M=\sum_{j=0}^r V_j$. Choose $s\in[\lceil r/2\rceil,r]$ with $E_s\le2M/r$, which is possible by averaging. Summing (5) up to $s-1$ yields

$$
\sum_{j=0}^{s-1} B_j\le E_s+\varepsilon M\le 3M/r. \tag{7}
$$

Since $8(s-1)\ge2r$, applying the induction hypothesis three times to each hereditary set $\{b>t\}$ gives

$$
\pi(\{b>t\}\cap B(o,2r))\le J_{k-1}^3\,\pi(\{b>t\}\cap B(o,s-1)).
$$

Integration over $t\ge0$ and (7) imply

$$
\sum_{j=0}^{2r} B_j\le 3J_{k-1}^3 M/r. \tag{8}
$$

Finally let $a=1+D/r$. Multiply (6) by $a^{-(j-s+1)}$ and sum from $j=s$ to $2r$. The $E_j$ terms telescope, leaving

$$
\varepsilon\sum_{j=s}^{2r}a^{-(j-s+1)} V_j
\le E_s+\sum_{j=s}^{2r} B_j.
$$

Since $a^{2r}\le e^{2D}$, the estimates on $E_s$ and (8) give

$$
\sum_{j=s}^{2r} V_j\le e^{2D}(2+3J_{k-1}^3) M.
$$

Adding the terms below $s$ proves (4). For example one can take

$$
J_k=\max\left\{D\sum_{i=0}^6 D^i,\ 1+e^{2D}(2+3J_{k-1}^3)\right\}.
$$

Apply (4) to $A=V$ at $k=L$. For real $r\ge1$ let $m=\lfloor r\rfloor$. Then $B(o,r)=B(o,m)$ and $B(o,2r)\subseteq B(o,4m)$, so two applications suffice. When $0<r<1$, $B(o,2r)$ contains at most $D+1$ vertices. Hence one can take $K_D=\max\{J_L^2,D(D+1)\}$. The comparison $1\le\pi(v)\le D$ gives the counting-measure assertion.

## 5. Pointwise diffusion

Let $a_n=\mathbb E_o[d(o,X_n)]$. For $n\ge1$ with $a_n>0$, [Brena, Hutchcroft and Münch, Proposition 2.6](https://arxiv.org/abs/2512.03968v2) gives

$$
a_n^2\le32n\log\frac{9\pi(B(o,4a_n))}{2\pi(B(o,a_n/8))}
\le32n\log\big((9/2)K_D^5\big).
$$

The second inequality uses five doublings. The bound also holds when $a_n=0$.

For completeness, here is the argument for the first inequality. Write $a=a_n>0$, $U=B(o,a/8)$, $W=B(o,4a)$ and $a_n(y)=\mathbb E_y[d(y,X_n)]$. Lipschitz contraction and the triangle inequality give $|a_n(y)-a|\le2d(y,o)$. For $y\in U$ we have $3a/4\le a_n(y)\le5a/4$. Markov's inequality, with $d(y,W^c)\ge31a/8$ when $W^c$ is nonempty, implies $P^n(y,W)\ge 2/3$.

The Doob martingale for $d(y,X_n)$ started at $y$ has increments bounded by two. Indeed, conditionally on the preceding position its next value is a 1-Lipschitz function on a set of diameter at most two. Returning to $U$ requires $d(y,X_n)\le a/4$. The Azuma–Hoeffding inequality therefore gives $P^n(y,U)\le2\exp(-a^2/(32n))$.

Write $P_U^n(H)$ for the probability of reaching $H$ at time $n$ from degree measure normalized on $U$. The operator $Q$ is a self-adjoint contraction on $\ell^2(\pi)$ by reversibility and Jensen's inequality, so $P^n$ is positive semidefinite. Applying Cauchy–Schwarz to $\langle u,P^n v\rangle_\pi$ for the indicators of $U,W$ gives

$$
\frac49\le P_U^n(W)^2
\le \frac{\pi(W)}{\pi(U)}P_U^n(U)P_W^n(W)
\le \frac{2\pi(W)}{\pi(U)}\exp\left(-\frac{a^2}{32n}\right).
$$

Rearrangement gives the claimed inequality.

For the variance, $M_j=P^{n-j}f(X_j)$ is the Doob martingale of $f(X_n)$ for $0\le j\le n$. Every $P^{n-j}f$ is 1-Lipschitz. For $j\ge1$, the conditional variance of $M_j$ given the past is at most the conditional mean square difference of $P^{n-j}f$ between $X_j$ and $X_{j-1}$. This is at most $1/2$ by laziness. Orthogonality of martingale differences gives $\operatorname{Var}_o(f(X_n))\le n/2$. Consequently

$$
\mathbb E_o[d(o,X_n)^2]\le L_D n,\qquad
L_D=32\log\big((9/2)K_D^5\big)+\tfrac12.
$$

To transfer the estimate to the simple walk, take $N\sim\operatorname{Binomial}(2n,1/2)$ independent of the entire path of $Y$. Then $Y_N$ has the law of $X_{2n}$. On this same path $d(Y_n,Y_N)\le |n-N|$, and $\mathbb E[(n-N)^2]=n/2$. The triangle inequality in $L^2$ yields

$$
\big(\mathbb E_o[d(o,Y_n)^2]\big)^{1/2}
\le \sqrt{2L_D n}+\sqrt{n/2}.
$$

Thus $C_D=(\sqrt{2L_D}+1/\sqrt2)^2$ suffices for both walks. The choice of root was arbitrary. $\square$

## Context and further checks

- [Bai, Cheng and Hua, *Bounded-degree graphs with nonnegative Ollivier–Ricci curvature have polynomial volume growth*](https://arxiv.org/abs/2612.08697) use perturbations of the radial distance on ordered geodesic trees. Their absolute volume bound and the bound in [Ding, Liu and Zhou](https://arxiv.org/abs/2612.15157) motivate Lemma 2. Only a coarse uniform polynomial bound is needed here.
- [Bai, Cheng and Hua, *Harmonic functions on graphs with nonnegative Ollivier–Ricci curvature*](https://arxiv.org/abs/2612.13096) discuss the general volume doubling problem.
- An [alternative proof in the working notes](harnack/trianglefree.md) gives a stronger comparison between individual layers by tracking successive weak and strict drift thresholds.
- The [explicit obstruction with a triangle](lit/triangle-obstruction.md) violates (1) for a hereditary set even though the graph has nonnegative curvature. It leaves the general diffusion conjecture open.
