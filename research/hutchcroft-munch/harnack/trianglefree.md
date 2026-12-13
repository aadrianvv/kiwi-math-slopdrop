# Comparison of individual spheres on triangle-free graphs

This is an alternative to the volume argument in the [main proof](../pointwise-diffusion.md). It controls the number of edges entering individual spheres, including after restriction to a set closed under taking parents.

## Theorem

Let $G$ be a connected, finite or infinite, undirected graph of maximum degree at most $D$, with at least two vertices. Assume its underlying simple graph is triangle-free. Parallel edges and loops are permitted. Count edges with multiplicity, and count each loop twice toward the degree. Let $Q$ be the simple random walk kernel and let $P=(I+Q)/2$. Suppose $W_1(P(x,\cdot),P(y,\cdot))\le 1$ for each adjacent pair $x,y$, with cost given by graph distance. We can enlarge $D$ to an integer at least two.

Fix any root $o$ and put $f(v)=d(o,v)$ and $S_s=\{v:f(v)=s\}$. A neighbor of $v$ at distance $f(v)-1$ from $o$ is a parent, one at distance $f(v)+1$ is a child, and one at distance $f(v)$ is a horizontal neighbor. A set $Y$ is **hereditary** if it contains all parents of its elements. Denote the number of parents of $v$ by $p(v)$ and the number of its children in $Y$ by $c_Y(v)$. In this note both counts are unnormalized. Define

$$
E_Y(s)=\sum_{v\in S_s\cap Y}p(v).
$$

For a constant $C_D$ depending only on the degree bound, every hereditary $Y$ and all integers $1\le r\le R\le 2r$ satisfy

$$
E_Y(R)\le C_D E_Y(r).
$$

Consequently $|S_R\cap Y|\le D C_D |S_r\cap Y|$. The constants are uniform in $o$.

## Drift restricted to a hereditary set

For each $v\in Y$ set

$$
b_Y(v)=\frac{c_Y(v)-p(v)}{\deg(v)}.
$$

If $x$ is a parent of $y\in Y$, then $b_Y(x)\ge b_Y(y)$. To prove this, adjoin every horizontal neighbor of $y$ and all its ancestors to $Y$, giving a hereditary set $Z$. The newly adjoined vertices have $f$-value at most $f(y)$, so no child of $y$ is added. A new child of $x$ would have to be a horizontal neighbor of $y$ and would complete a triangle. Thus $c_Z(x)=c_Y(x)$ and $c_Z(y)=c_Y(y)$.

The function $g=f-\mathbf 1_{V\setminus Z}$ is 1-Lipschitz by heredity and increases by one from $x$ to $y$. Write $\Delta=Q-I$. The curvature assumption gives $Pg(y)-Pg(x)\le 1$ by coupling, so $\Delta g(x)\ge\Delta g(y)$. For $v\in Z$ we have

$$
\deg(v)\Delta g(v)=c_Z(v)-p(v)-\#\{\text{horizontal neighbors of }v\text{ outside } Z\}.
$$

The last count vanishes at $y$, giving $b_Y(x)\ge\Delta g(x)\ge\Delta g(y)=b_Y(y)$ as claimed. In particular both sets

$$
\mathcal Q(Y)=\{v\in Y:c_Y(v)\ge p(v)\},
\qquad
\mathcal H(Y)=\{v\in Y:c_Y(v)>p(v)\}
$$

are hereditary. Both operators preserve inclusion.

## A uniform bound on the number of strict thresholds

We need that $\mathcal H^K(V)=\varnothing$ for some $K=K(D)$. Here is a short proof of the required growth bound using the splitting argument of [Ding, Liu and Zhou, Proposition 3.1](https://arxiv.org/abs/2612.15157). For any $v\in Y$, put $k=\lfloor D(1+b_Y(v))\rfloor$. The number of vertices reachable from $v$ by $\ell$ successive child steps in $Y$ is at most $\binom{\ell+k}{k}$.

Indeed, induct on $\ell+k$. At $\ell=0$ the bound is exact. If $v$ has no child in $Y$ there is nothing to prove for $\ell>0$. This includes $k=0$ since one child gives $b_Y(v)\ge-1+2/D$. Otherwise fix one child $w\in Y$. The vertices reachable through $w$ contribute at most $\binom{\ell-1+k}{k}$ by drift monotonicity and induction. Delete $w$ and all its descendants from $Y$. The remaining set is hereditary, still contains $v$, and its drift at $v$ is smaller by at least $1/D$. Every target not reachable through $w$ is still reachable in the remaining set. Its group therefore contributes at most $\binom{\ell+k-1}{k-1}$. Adding the bounds proves the claim.

If $v\in\mathcal H^K(V)$, let $A_0=\{v\}$. Recursively let $A_{i+1}$ comprise the children in $\mathcal H^{K-i-1}(V)$ of vertices of $A_i$ for $0\le i<K$. Put $W_i=\sum_{w\in A_i}p(w)$. Every vertex in $A_i$ has at least one more child in the next set than its number of parents. Therefore

$$
W_{i+1}\ge W_i+|A_i|\ge (1+1/D)W_i,
\qquad W_1\ge 1.
$$

The splitting bound with $k\le 2D$ gives $W_K\le D\binom{K+2D}{2D}$. Choosing $K$ so that $(1+1/D)^{K-1}$ exceeds this quantity proves the assertion.

Define $h(Y)=\min\{k\ge0:\mathcal H^k(Y)=\varnothing\}$. This integer is at most $K$. Whenever $h(Y)>0$ and $Z\subseteq Y$ is hereditary, $h(\mathcal H(Z))\le h(Y)-1$.

## Induction for sphere comparison

We prove the theorem by induction on $h(Y)$, with constants $L_h\ge1$ nondecreasing in $h$. The case $h=0$ is empty. For $r<8$, use $E_Y(s+1)=\sum_{v\in S_s\cap Y}c_Y(v)\le D E_Y(s)$ for $s\ge1$, which follows from heredity and $p(v)\ge1$ off the root.

Suppose $h=h(Y)>0$, assume the result at all smaller heights, and let $r\ge8$. Put $Y_j=\mathcal Q^j(Y)$ and $G_j=\mathcal H(Y_j)$ for $j\ge0$. Both nested families consist of hereditary sets and $h(G_j)\le h-1$.

### A bound from earlier spheres

For $0\le j\le\lfloor r/2\rfloor$, put $a_j=r-j-1$. Then

$$
\begin{aligned}
 E_{Y_j}(a_j+1)-E_{Y_{j+1}}(a_j)
 &=\sum_{v\in S_{a_j}\cap Y_j}
    \left(c_{Y_j}(v)-\mathbf 1_{\{v\in Y_{j+1}\}}p(v)\right)\\
 &\ge E_{G_j}(a_j)/D .
\end{aligned}
$$

The summands are nonnegative and are at least one on $G_j$. Telescoping in $j$ yields

$$
\sum_{j=0}^{\lfloor r/2\rfloor} E_{G_j}(a_j)\le D E_Y(r). \tag{1}
$$

For any integer $r\le s\le 2r$ we have $a_j\ge r/2-1\ge r/4$. The induction hypothesis iterated at most three times therefore gives

$$
E_{G_j}(s)\le L_{h-1}^3 E_{G_j}(a_j). \tag{2}
$$

### Weights for the later spheres

For $v\in Y$ define $\theta(v)=\sup\{j\ge0:v\in Y_j\}$, allowing $\infty$. This counts how many weak thresholds retain $v$. If $w$ is a child of $v$ in $Y$, then $\theta(w)\le\theta(v)$. If $\theta(v)=t<\infty$, at most $p(v)-1$ children of $v$ in $Y$ have $\theta(w)=t$, since $v\notin\mathcal Q(Y_t)$.

For an integer $\ell\ge0$ representing the number of layers still to travel, set

$$
\begin{aligned}
  \alpha&=\log(2D), &\beta&=-\log(1-1/(2D)),\\
  F(t,\ell)&=\min\{1,\exp(\alpha t-\beta\ell)\}\quad (t\ge0),&
  F(-1,\ell)&=0,\qquad F(\infty,\ell)=1,\\
  \delta_j(\ell)&=F(j,\ell)-F(j-1,\ell) \quad (j\ge0).
\end{aligned}
$$

The $\delta_j(\ell)$ are nonnegative and sum to one. For $v\in S_s\cap Y$, $r\le s<R$, write $\ell=R-s$. We claim

$$
\sum_{\substack{w\in Y\\w\text{ child of }v}} F(\theta(w),\ell-1)
 \le p(v) F(\theta(v),\ell)+
 D\sum_{j\ge0}\delta_j(\ell-1)\mathbf 1_{\{v\in G_j\}} . \tag{3}
$$

If $F(\theta(v),\ell)<1$, the finite value $t=\theta(v)$ and the count of children with the same value imply that the left side is at most

$$
 e^\beta F(t,\ell)\left[p(v)-1+D e^{-\alpha}\right]
 \le p(v) F(t,\ell).
$$

The last inequality uses $p(v)\le D$. If $F(\theta(v),\ell)=1$, the left side equals $\sum_j\delta_j(\ell-1)c_{Y_j}(v)$. Whenever $v\notin Y_j$, heredity gives $c_{Y_j}(v)=0$. At $v\in Y_j$ the bound $c_{Y_j}(v)\le p(v)+D\mathbf 1_{\{v\in G_j\}}$ follows by definition. This proves (3).

Summing (3) over the layer turns its left side into the weighted sum of $p(w)$ on the next layer by heredity. Telescope in $s$ from $r$ to $R-1$. Since $F(t,0)=1$ for all $t\ge0$, and $p(v)\ge1$ off the root, we obtain

$$
 E_Y(R)\le E_Y(r)+D\sum_{s=r}^{R-1}\sum_{j\ge0}\delta_j(R-s-1)E_{G_j}(s). \tag{4}
$$

Only $j\le\lceil\beta(r-1)/\alpha\rceil$ occur. Since $\beta/\alpha\le\log(4/3)/\log 4<1/4$, all such $j$ are at most $\lfloor r/2\rfloor$. Moreover

$$
\sup_{j\ge0}\sum_{\ell\ge0}\delta_j(\ell)
\le 2+\alpha/\beta+\frac{1}{1-e^{-\beta}}=:M_D .
$$

Indeed, for $j\ge1$ the term $\delta_j(\ell)$ vanishes when $\beta\ell\le\alpha(j-1)$, is at most one for $\alpha(j-1)<\beta\ell\le\alpha j$, and is bounded by $\exp(\alpha j-\beta\ell)$ afterward. For $j=0$ the bound is a geometric sum.

Combining (1), (2), and (4) gives $E_Y(R)\le (1+D^2 M_D L_{h-1}^3) E_Y(r)$. Taking $L_0=1$ and $L_h=\max\{D^7,1+D^2 M_D L_{h-1}^3\}$ completes the induction. In the theorem one may take $C_D$ equal to the induction constant $L_{K(D)}$. $\square$

## Consequences

For $s\ge1$, apply the theorem with $r=\lceil s/2\rceil$ to bound $|S_s\cap Y|$ by $D C_D |S_r\cap Y|$. Summing gives $|B(o,2m)\cap Y|\le(1+2D C_D)|B(o,m)\cap Y|$ for each positive integer $m$. In particular the entire graph has volume doubling, also for degree measure by $1\le\deg(v)\le D$. The [pointwise diffusion argument](../pointwise-diffusion.md#5-pointwise-diffusion) now applies.
