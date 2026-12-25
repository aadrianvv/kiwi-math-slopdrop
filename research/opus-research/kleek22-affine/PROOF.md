# The affine case of Klee's problem K22: the least dimension of a polytope, or convex body, with every n-polytope with r+1 facets as a section

*AI-generated research draft. It has not been peer reviewed.*

## 0. The question and the answer

### 0.1 Sources

* **[K22]** V. Klee, *Unsolved Problems in Intuitive Geometry* (1960), problem K22, printed p. 56
 ([retyped edition, 2010, PDF p. 60](https://sites.math.washington.edu/~reu/papers/2010/mark/Unsolved_Problems_In_Intuitive_Geometry.pdf#page=60)):

 > "For each pair of integers $n$ and $r$ with $2\le n\le r$, determine the smallest possible dimension $A^f(n,r)$ (resp. $S^f(n,r)$) of a convex polyhedron $P$ such that every
 > $n$-dimensional convex polyhedron having $r+1$ maximal faces is affinely equivalent (resp. similar) to some proper section of $P$. (By *proper section* of $P$ we mean the
 > intersection of $P$ with a flat which intersects the relative interior of $P$.)"

* **[Kl]** V. Klee, *Polyhedral sections of convex bodies*, Acta Math. 103 (1960), 243–267. Here a convex body is a bounded closed convex set, "a section of $K$ is the intersection of $K$ with some flat", and it is proper if
 it includes a relatively interior point of $K$. $\xi^{a,f}(n,r)$ is the smallest $k$ such that some $k$-dimensional convex body has every $n$-dimensional convex polyhedron with $r+1$ maximal faces as a proper section, up to affine
 equivalence. Theorem 4.2 there gives $\frac{n}{n+1}(r+1)\le\xi^{a,f}(n,r)\le r$. The upper bound is Davis's remark that every convex polyhedron with *at most* $r+1$ maximal faces is affinely equivalent to a proper section of an $r$-simplex.

[K22] repeats these bounds, and says that they give $\xi^{a,f}(n,r)=A^f(n,r)=r$ for $r<2n+1$, but that it is not known whether $A^f(2,5)$ is 4 or 5, or whether $A^f(2,5)=\xi^{a,f}(2,5)$. (Two slips in the retyped page: the displayed formula has "$\xi^{a,f}(n,r)=A^f(n,r)$" where
the next sentence shows that only $\le$ was known; and "equal to $r$ or to 5" should read "to $r$ or to 4", as Grünbaum's comment there says.)

### 0.2 Notation, side by side

| Klee | here |
|---|---|
| convex polyhedron (bounded), maximal face | polytope, facet |
| $n$, $r$ | $n$, $r$; $N=r+1$ is the number of facets |
| $A^f(n,r)$ | least dimension of a **polytope** having every $n$-polytope with exactly $N$ facets as a proper section, up to affine equivalence |
| $\xi^{a,f}(n,r)$ | the same for a **convex body** (compact, convex) |
| $S^f$, $\xi^{s,f}$ (similarity); $A^v$, $\xi^{a,v}$ etc. ("$r+1$ vertices") | not treated, except $A^v(2,r)=A^f(2,r)$ and $\xi^{a,v}(2,r)=\xi^{a,f}(2,r)$, which hold because a polygon has as many sides as vertices |

A *section* of $K$ is $K\cap E$ with $E$ a flat; it is *proper* if $E$ meets the relative interior of $K$. A polytope is always contained in its own affine hull, so a $d$-dimensional polytope or body may be taken as a subset of $\mathbb R^d$ with interior points.
Since polytopes are convex bodies, $\xi^{a,f}\le A^f$.

### 0.3 The theorem

> **Theorem.** Let $2\le n\le r$ be integers. Then
> $$A^f(n,r)=\xi^{a,f}(n,r)=\Big\lceil\frac{n(r+1)}{n+1}\Big\rceil .$$
> The values do not change if "every $n$-polytope with exactly $r+1$ facets" is replaced by "every $n$-polytope with at most $r+1$ facets".

So the affine half of K22 is **solved**, for all $n$ and $r$, subject to review. For instance $A^f(2,5)=\xi^{a,f}(2,5)=4$.

Klee asks about exactly $r+1$ facets. The "at most" form (the form of Davis's remark) is an addition; it costs only a few lines, marked (†), and the reader interested in K22 alone can skip those lines.

**Plan.** Section 1 gives the lower bound, by counting parameters. For the upper bound put $d=\lceil nN/(n+1)\rceil$. Section 2 defines *charts*: polyhedra of dimension $d$ in $\mathbb R^N$ which have a given polytope as a section, the facet distances being the coordinates.
Sections 3–6 show that finitely many charts, of two kinds (cone type, and simplex $\times$ cone), serve for all polytopes; near-degenerate polytopes are controlled by working over a non-archimedean field. Sections 7–9 place these finitely many
unbounded polyhedra in one $\mathbb R^d$ in such a way that a large bounded part of each satisfies the inequalities of all the others. The convex hull of these parts is the polytope sought.

Throughout, $|\cdot|$ is the Euclidean norm, $x\cdot y$ the inner product, $B(p,\rho)$ the closed ball. For $u\in\mathbb R^n$ put $\hat u=(1,u)\in\mathbb R^{n+1}$, and $e=(1,0,\dots,0)=\hat0$. For $U=(u_1,\dots,u_N)\in(\mathbb R^n)^N$ put
$$Q_U=\{w\in\mathbb R^n:\ u_i\cdot w\le1\ \ (1\le i\le N)\}.$$
Points $u_1,\dots,u_N$ are *in convex position* if $u_i\notin\operatorname{conv}\{u_j:j\ne i\}$ for every $i$; in particular they are distinct. By polarity: if $Q$ is an $n$-polytope with exactly $N$ facets and $0\in\operatorname{int}Q$, then $Q=Q_U$ for a tuple $U$ in convex position with $0\in\operatorname{int}\operatorname{conv}U$ (the vertices of the polar polytope), and
conversely each such $U$ gives an $n$-polytope with exactly $N$ facets, the $i$-th one lying in $\{u_i\cdot w=1\}$. $\operatorname{sgn}x\in\{-1,0,1\}$.

## 1. The lower bound

**Proposition 1.** *If a $d$-dimensional convex body $K$ has every $n$-polytope with exactly $N$ facets as a proper section up to affine equivalence, then $(n+1)d\ge nN$. Hence $A^f(n,r)\ge\xi^{a,f}(n,r)\ge\lceil n(r+1)/(n+1)\rceil$.*

This is Klee's bound ([Kl, Theorem 4.2]); he proves it with the Hausdorff dimension of spaces of sections. The following proof is direct and covers polytopes and bodies alike.

*Proof.* Let $K\subset\mathbb R^d$ have interior points. For $p\in\operatorname{int}K$ and $x\in\mathbb R^d$ let $j_p(x)=\inf\{t>0:p+x/t\in K\}$, the gauge of $K-p$ at $x$.

*(a) $j_p(x)$ is locally Lipschitz in $(p,x)\in\operatorname{int}K\times\mathbb R^d$.* Let $B(p_0,2\rho)\subset K$ and consider $p,q\in B(p_0,\rho)$, so that $B(p,\rho),B(q,\rho)\subset K$. Then $j_p(x)\le|x|/\rho$, and since $j_p$ is subadditive, $|j_p(x)-j_p(x')|\le|x-x'|/\rho$.
Let $p\ne q$, let $t>0$ with $p+x/t\in K$, and put $s=t|p-q|/\rho$. Then
$$q+\frac x{t+s}=\frac t{t+s}\Big(p+\frac xt\Big)+\frac s{t+s}\Big(q+\frac ts(q-p)\Big),$$
and the last bracket is in $B(q,\rho)\subset K$. So $j_q(x)\le t+s$. Taking the infimum over $t$, $j_q(x)\le j_p(x)(1+|p-q|/\rho)\le j_p(x)+|x||p-q|/\rho^2$. With the roles of $p,q$ exchanged this proves (a).

*(b) The section map.* Affine maps $\varphi:\mathbb R^n\to\mathbb R^d$, $\varphi(w)=p+Aw$, form a space $\mathbb R^{(n+1)d}$. Let $\mathcal O$ be its open subset given by $p\in\operatorname{int}K$. For $\varphi\in\mathcal O$ the gauge of the closed convex set $\varphi^{-1}(K)$, which has $0$ in its interior, is
$g_\varphi(w)=j_p(Aw)$. For fixed $w$ it is locally Lipschitz in $\varphi$, by (a).

*(c) Coordinates for polytopes.* Let $\Omega\subset\mathbb R^{nN}$ be the set of $U$ in convex position with $0\in\operatorname{int}\operatorname{conv}U$. It is open, and not empty since $N\ge n+1$. Fix $U^0\in\Omega$. In the relative interior of the $i$-th facet of $Q_{U^0}$ choose $n$ affinely independent points $w_{i1},\dots,w_{in}$; as the hyperplane
$u_i^0\cdot w=1$ misses $0$, they are linearly independent. We have $u^0_i\cdot w_{ij}=1$ and $u^0_l\cdot w_{ij}<1$ for $l\ne i$. So there is an open neighbourhood $O\subset\Omega$ of $U^0$ such that for $U\in O$ and all $i,j$, $u_i\cdot w_{ij}=\max_lu_l\cdot w_{ij}>0$, and this number is the gauge of $Q_U$ at $w_{ij}$.
The linear map $L:\mathbb R^{nN}\to\mathbb R^{nN}$, $L(U)=(u_i\cdot w_{ij})_{i,j}$, is bijective.

*(d) Conclusion.* Let $\Psi:\mathcal O\to\mathbb R^{nN}$, $\Psi(\varphi)=(g_\varphi(w_{ij}))_{i,j}$, a locally Lipschitz map. Let $U\in O$. By assumption there are a flat $E$ meeting $\operatorname{int}K$ and an affine isomorphism from $\operatorname{aff}Q_U=\mathbb R^n$ onto $\operatorname{aff}(K\cap E)$ taking $Q_U$ to $K\cap E$. Since $E$ meets $\operatorname{int}K$, $\operatorname{aff}(K\cap E)=E$ and the relative interior of $K\cap E$ is $E\cap\operatorname{int}K$.
So this isomorphism, seen as a map $\varphi:\mathbb R^n\to\mathbb R^d$, has $\varphi^{-1}(K)=Q_U$ and $\varphi(0)\in\operatorname{int}K$. Hence $\varphi\in\mathcal O$ and $\Psi(\varphi)=L(U)$. Thus $\Psi(\mathcal O)$ contains the nonempty open set $L(O)$. But if $a<b$, a locally Lipschitz map from an open subset of $\mathbb R^a$ to $\mathbb R^b$ has an image of measure zero: the domain is a countable
union of cubes on which the map is Lipschitz, and such a cube, cut into $q^a$ equal cubes, has image covered by $q^a$ balls of radius $O(1/q)$, of total volume $O(q^{a-b})\to0$. So $(n+1)d\ge nN$. $\square$

*Remark.* For polytopes the word "proper" is not needed in Proposition 1. A nonempty section $P\cap E$ of a polytope is a proper section of the smallest face $G$ of $P$ containing it. For each of the finitely many faces $G$, the set of $U\in O$ such that $Q_U$ is a proper section of $G$ up to affine equivalence is a null set by (d) if $(n+1)\dim G<nN$.

**Notation for the rest.** Write $N=k(n+1)+s$ with $k\ge1$, $0\le s\le n$. Then
$$\Big\lceil\frac{nN}{n+1}\Big\rceil=N-\Big\lfloor\frac N{n+1}\Big\rfloor=N-k=kn+s .$$

## 2. Normalised tuples and charts

### 2.1 Normalisation

Let $\mathcal U_N$ be the set of all $U=(u_1,\dots,u_N)\in(\mathbb R^n)^N$, repetitions allowed, with
$$|u_i|\le1\ \ (1\le i\le N),\qquad B(0,\tfrac1n)\subset\operatorname{conv}\{u_1,\dots,u_N\}, \tag{2.1}$$
and let $\mathcal U_N^\circ$ be the set of those $U\in\mathcal U_N$ which are in convex position.

**Lemma 2.** *(i) If $U\in\mathcal U_N$, then $B(0,1)\subset Q_U\subset B(0,n)$. (ii) Every $n$-polytope with exactly $N$ facets is affinely equivalent to $Q_U$ for some $U\in\mathcal U_N^\circ$. (iii) (†) Every $n$-polytope with at most $N$ facets is affinely equivalent to $Q_U$ for some $U\in\mathcal U_N$.*

*Proof.* (i) The first inclusion is clear. If $w\in Q_U$, $w\ne0$, then $w/(n|w|)$ is a convex combination of the $u_i$, so $|w|/n=w\cdot w/(n|w|)\le\max_iu_i\cdot w\le1$. (ii) By John's theorem on ellipsoids of maximal volume, the polytope has an affine image $Q$ with $B(0,1)\subset Q\subset B(0,n)$. Write $Q=Q_U$
with $U$ in convex position, $0\in\operatorname{int}\operatorname{conv}U$. The first inclusion gives $|u_i|\le1$. The second gives $B(0,1/n)\subset Q^\circ=\operatorname{conv}\{u_i\}$ for the polar body $Q^\circ$. (iii) Apply (ii) with the actual number $N'\le N$ of facets and repeat one point $N-N'$ times. $\square$

### 2.2 Charts

A **chart** of size $N$ is a real $k\times N$ matrix of rank $k$ whose rows are called $\rho^1,\dots,\rho^{k-1}$ (*relation rows*) and $h$. Its polyhedron is
$$P_{\mathcal C}=\{z\in\mathbb R^N:\ z\ge0,\ \rho^j\cdot z=0\ (1\le j\le k-1),\ h\cdot z=1\},$$
and $A_{\mathcal C}$ denotes the affine space of dimension $N-k$ given by the equations alone. The chart **covers** $U\in(\mathbb R^n)^N$ **with weights** $\lambda\in\mathbb R^N$ if
$$\lambda_i>0\ (1\le i\le N),\qquad\sum_i\rho^j_i\lambda_i\hat u_i=0\ (1\le j\le k-1),\qquad\sum_ih_i\lambda_i\hat u_i=e. \tag{2.2}$$

**Lemma 3.** *Let $\mathcal C$ cover $U\in\mathcal U_N$ with weights $\lambda$, and let $\varphi(w)=(\lambda_i(1-u_i\cdot w))_{1\le i\le N}$. Then $\varphi$ is an injective affine map $\mathbb R^n\to A_{\mathcal C}$, $\varphi^{-1}(P_{\mathcal C})=Q_U$, and $\varphi(0)=\lambda$ has only positive coordinates. In particular $P_{\mathcal C}$ has dimension $N-k$.*

*Proof.* Taking the inner product of the vector equations (2.2) with $(1,-w)$ gives $\rho^j\cdot\varphi(w)=0$ and $h\cdot\varphi(w)=1$. Since $\lambda_i>0$, $\varphi(w)\ge0$ means $w\in Q_U$. By (2.1) the $u_i$ span $\mathbb R^n$, so $\varphi$ is injective. The point $\lambda\in A_{\mathcal C}$ satisfies all inequalities $z_i\ge0$ strictly. $\square$

Two types of charts are used.

* **Type I** (cone type): there is $z^0\in\mathbb R^N$ with all $z_i^0>0$, $\rho^j\cdot z^0=0$ for all $j$ and $h\cdot z^0=0$. Then the recession cone $\{z\ge0:\rho^j\cdot z=0,\ h\cdot z=0\}$ of $P_{\mathcal C}$ has dimension $N-k$ (if $P_{\mathcal C}\neq\emptyset$).
* **Type II$_m$** (product type), $m\ge2$: there is a set $M_+$ of $m$ indices such that $h$ is the indicator function of $M_+$ and all relation rows vanish on $M_+$. Then $P_{\mathcal C}=\Delta_m\times E$, where $\Delta_m=\{\delta\in\mathbb R^m_{\ge0}:\sum\delta_i=1\}$ is the simplex in the coordinates of $M_+$, and
 $E=\{z\in\mathbb R^{N-m}_{\ge0}:\rho^j\cdot z=0\ \forall j\}$ is a cone. If the chart covers some $U\in \mathcal U_N$, then $E$ contains a strictly positive point (part of $\lambda$), so $\dim E=(N-m)-(k-1)=N-k-(m-1)$; the $k-1$ relation rows are independent and vanish on $M_+$.

## 3. The non-archimedean field

Let $K=\mathbb R^{\mathbb N}/\mathcal F$ be the ultrapower of $\mathbb R$ for a fixed nonprincipal ultrafilter $\mathcal F$ on $\mathbb N$. It is an ordered field containing $\mathbb R$. **Łoś's theorem:** a first-order formula in the language of ordered fields holds in $K$ for elements $[x_\nu]$ if and only if the set of $\nu$ for which it holds in $\mathbb R$ for $x_\nu$ is in $\mathcal F$.
In particular a first-order sentence is true in $K$ if and only if it is true in $\mathbb R$.

An element of $K$ is *finite* if its absolute value is less than some natural number, *infinite* otherwise, *infinitesimal* if its absolute value is less than every positive real, and a *unit* if it is finite and not infinitesimal. Sums and products of finite elements are finite; the inverse of a unit is a unit. A finite $x$ has a *standard part*
$\bar x\in\mathbb R$, with $x-\bar x$ infinitesimal; $x\mapsto\bar x$ is a ring homomorphism from the finite elements to $\mathbb R$. Standard parts of vectors and matrices are taken entrywise.

The conditions (2.1) and "convex position" are first-order formulas in the coordinates of $U$: they say $\sum_l u_{il}^2\le1$; for all $x$ with $n^2\sum_lx_l^2\le1$ there are $\mu_i\ge0$ with $\sum\mu_i=1$, $\sum\mu_iu_i=x$; and for no $i$ are there $\mu_j\ge0$ $(j\ne i)$ with $\sum\mu_j=1$, $\sum\mu_ju_j=u_i$.
Let $\mathcal U_N(K)$ and $\mathcal U_N^\circ(K)$ be the sets of tuples in $(K^n)^N$ satisfying them over $K$. We use indices and points interchangeably, so for a set $T$ of indices we speak of "the points of $T$" (repetitions being counted) and write $\hat y$ for $\hat u_y$.

**Bar-bases.** A set $B$ of $n+1$ indices is a *bar-basis* if the standard parts of $\hat b$, $b\in B$, form a basis of $\mathbb R^{n+1}$; equivalently, $\det(\hat b)_{b\in B}$ is a unit. Then the $\hat b$ form a basis of $K^{n+1}$, and by Cramer's rule every vector with finite entries has finite coordinates in this basis.

**Lemma 4.** *Every $U\in\mathcal U_N(K)$ contains a bar-basis. If $U\in\mathcal U^\circ_N(K)$, then $u_i\ne0$ for all $i$.*

*Proof.* The coordinates of $U$ are finite. For a real unit vector $v$, $v/n$ is a convex combination (over $K$) of the $u_i$, so $\max_iu_i\cdot v\ge1/n$ and $\max_i\bar u_i\cdot v\ge1/n$. So $0$ is interior to $\operatorname{conv}\{\bar u_i\}\subset\mathbb R^n$, the $\bar u_i$ affinely span $\mathbb R^n$, and $n+1$ of the vectors $\hat{\bar u}_i$ form a basis of $\mathbb R^{n+1}$.
The second statement is a first-order sentence which is true over $\mathbb R$, since a vertex of $\operatorname{conv}U$ is not an interior point; so it is true over $K$. $\square$

The standard parts $\bar u_i$ may coincide, and may lie on common hyperplanes in any way. Nothing about them is used except Lemma 4.

A chart with **rational** entries is given by the same matrix over $\mathbb R$ and over $K$. It *covers $U\in(K^n)^N$ with finite weights* if (2.2) holds with finite $\lambda_i\in K$, $\lambda_i>0$. The $\lambda_i$ may be infinitesimal.

## 4. Building a chart

Here $U\in\mathcal U_N(K)$, $N=k(n+1)+s$, $0\le s\le n$, $k\ge1$.

### 4.1 Block systems

A **block system** for $U$ is a partition of the $N$ indices into a bar-basis $B$, a set $S$ of $s$ indices, and *blocks* $T_1,\dots,T_{k-1}$ of $n+1$ indices each, where every $T_j$ is equipped with one of the following:

* (i) a *pivot* $w_j\in T_{j+1}\cup\dots\cup T_{k-1}\cup B\cup S$ and an identity $\hat w_j=\sum_{y\in T_j}\beta_y^j\hat y$ with all $\beta^j_y\in K$ finite; or
* (ii) no pivot, and an identity $0=\sum_{y\in T_j}\beta_y^j\hat y$ with $\max_y|\beta^j_y|=1$.

First coordinates give
$$\textstyle\sum_{y\in T_j}\beta^j_y=1\ \text{ in case (i)},\qquad\sum_{y\in T_j}\beta^j_y=0\ \text{ in case (ii)}. \tag{4.1}$$

*Relation rows.* $\rho^j$ has the entry $-\operatorname{sgn}\beta^j_y$ at $y\in T_j$, the entry $1$ at the pivot $w_j$ in case (i), and $0$ elsewhere.

*Weights.* Let positive finite weights on $B\cup S$ be given. Define weights on $T_{k-1},T_{k-2},\dots,T_1$, in this order: $\lambda_y=|\beta^j_y|\lambda_{w_j}$ in case (i) and $\lambda_y=|\beta^j_y|$ in case (ii) if $\beta^j_y\ne0$, and $\lambda_y=1$ if $\beta_y^j=0$. All weights are positive and finite, and
$\sum_i\rho^j_i\lambda_i\hat u_i=0$ for all $j$. This holds for *every* choice of positive finite weights on $B\cup S$, and in case (ii) the weights on $T_j$ do not depend on that choice.

*Extension property.* Let $1\le j_0\le k$, and let values $z_i\ge0$ in $\mathbb R$ be given on $B\cup S\cup\bigcup_{j\ge j_0}T_j$. Then they extend to a vector $z\in\mathbb R^N_{\ge0}$ with $\rho^j\cdot z=0$ for all $j<j_0$. Indeed go through $T_{j_0-1},\dots,T_1$ in this order. In case (i), by (4.1), some $\beta^j_y>0$; put $z_y=z_{w_j}$ for one such $y$ and $0$ at the other points of $T_j$. In case (ii) put $z=0$ on $T_j$.

*Rank.* If $h$ is a row with $\sum_ih_i\lambda_i\hat u_i=e$, then $\rho^1,\dots,\rho^{k-1},h$ are linearly independent. Indeed $\rho^j\cdot\lambda=0$ and $h\cdot\lambda=1$ (first coordinates), so in a vanishing combination $h$ has coefficient $0$. Let $j$ be the smallest index such that $\rho^j$ has a nonzero coefficient. The rows $\rho^{j'}$ with $j'>j$
vanish on $T_j$, because $T_{j'}$ and $w_{j'}$ lie outside $T_j$. But $\rho^j$ is not zero on $T_j$, by (4.1) or by $\max|\beta^j_y|=1$. This is a contradiction.

*Criterion for type I.* Let $h$ be a rational row and $\lambda$ positive weights such that (2.2) holds, and suppose there is $z^-\in\mathbb R^N_{\ge0}$ with $\rho^j\cdot z^-=0$ for all $j$ and $h\cdot z^-<0$. Then the chart has type I. Indeed $|h\cdot z^-|\,\lambda+z^-\in K^N$ is strictly positive, and it is annihilated by all $\rho^j$ and by $h$, as $h\cdot\lambda=1$. So the
first-order sentence "there is $z^0>0$ with $\rho^j\cdot z^0=0$, $h\cdot z^0=0$" (with rational coefficients) is true in $K$, hence in $\mathbb R$.

*A convention.* If $e+a\hat y=\sum_{b\in B}\alpha'_b\hat b$ with $y \notin B$, $a\ge0$ finite, the $\alpha_b'$ are finite because $B$ is a bar-basis. "**Take $h$, $\lambda$ on $B$ from $\alpha'$**" means $h_b=\operatorname{sgn}\alpha'_b$ and $\lambda_b=|\alpha'_b|$, or $\lambda_b=1$ if $\alpha'_b=0$. Then $\sum_Bh_b\lambda_b\hat b=e+a\hat y$.

### 4.2 The case $s\ge1$

**Lemma 5.** *Let $s\ge1$ and $U\in\mathcal U_N(K)$. Then a rational chart of type I covers $U$ with finite weights.*

*Proof.* *A block system exists.* Let $B$ be a bar-basis (Lemma 4) and $R$ the set of all $N$ indices. Do the following $k-1$ times. We have $|R|\ge2(n+1)+s$, so $|R\setminus B|\ge n+1+s\ge n+2$. Choose $n+2$ indices in $R\setminus B$. The corresponding vectors in $K^{n+1}$ satisfy a nontrivial linear relation. Let $w$ be an index whose coefficient has the largest absolute value,
and $T$ the set of the other $n+1$. Dividing, $\hat w=\sum_{y\in T}\beta_y\hat y$ with $|\beta_y|\le1$. Take $T$ as the next block, with pivot $w$, and remove $T$ from $R$. The pivot stays in $R$, so it lies in a later block or in the final $R$. At the end $|R|=n+1+s$, and $S=R\setminus B$ has $s$ elements.

*The row $h$.* Take $v\in S$, write $e+\hat v=\sum_B\alpha'_b\hat b$, and take $h,\lambda$ on $B$ from $\alpha'$. Put $h_v=-1$, $\lambda_v=1$; $h=0$, $\lambda=1$ on $S\setminus v$; $h=0$ on all blocks, with the weights of 4.1 there. Then $\sum h_i\lambda_i\hat u_i=(e+\hat v)-\hat v=e$, so (2.2) holds, and the entries are rational. Let $z^-$ be $1$ at $v$ and $0$ on the
rest of $B\cup S$, extended to all blocks. Then $h\cdot z^-=-1$, and the criterion applies. $\square$

Convex position was not used, nor that the points are distinct.

### 4.3 The case $s=0$

**Lemma 6.** *Let $s=0$, $k\ge2$, $U\in\mathcal U^\circ_N(K)$, and let a block system be given (with $S=\emptyset$). Write $e=\sum_{b\in B}\alpha_b\hat b$. Then a rational chart covers $U$ with finite weights, and it is of type I, or of type II$_m$ with $m\geq 2$. More precisely: it is of type I if some block has no pivot; and if a block has a pivot $x\in B$, it is of type I, or of type II$_m$ with $2\le m\le n$.*

*Proof.* The $\alpha_b$ are finite and $\sum\alpha_b=1$. Four cases exhaust all possibilities.

**Case 1: some $\alpha_{b_0}<0$.** Take $h,\lambda$ on $B$ from $\alpha$, and $h=0$ on the blocks. Then (2.2) holds. Let $z^-$ be $1$ at $b_0$ and $0$ on $B\setminus b_0$, extended to all blocks. Then $h\cdot z^-=-1$: type I.

**Case 2: some $T_j$ has no pivot.** Write $\beta=\beta^j$. Since $\sum_y\beta_y=0$ and $\beta\ne0$, there are $y_0,y_1\in T_j$ with $\beta_{y_0},\beta_{y_1}$ nonzero and of opposite signs. Here $\lambda_{y_0}=|\beta_{y_0}|$ whatever the weights on $B$ are. Write $e+|\beta_{y_0}|\hat y_0=\sum_B\alpha'_b\hat b$, take $h,\lambda$ on $B$ from $\alpha'$, put $h_{y_0}=-1$ and
$h=0$ at all other points of the blocks. Then $\sum h_i\lambda_i\hat u_i=(e+|\beta_{y_0}|\hat y_0)-|\beta_{y_0}|\hat y_0=e$, so (2.2) holds. Let $z^-$ be $1$ at $y_0$ and $y_1$, and $0$ at the rest of $T_j$, on $B$, and on $T_{j'}$ for $j'>j$. Then $\rho^{j'}\cdot z^-=0$ for $j'>j$, because $\rho^{j'}$ is supported on later blocks and $B$; and
$\rho^j\cdot z^-=-\operatorname{sgn}\beta_{y_0}-\operatorname{sgn}\beta_{y_1}=0$. Extend $z^-$ to $T_{j'}$, $j'<j$. As $h\cdot z^-=h_{y_0}=-1$: type I.

**Case 3: all $\alpha_b\ge0$, and some $T_j$ has a pivot $b\in B$ with $\alpha_b>0$** ($\alpha_b$ may be infinitesimal). Write $\beta=\beta^j$, so $\hat b=\sum_{y\in T_j}\beta_y\hat y$ and $\sum\beta_y=1$. There is $y_0$ with $\beta_{y_0}\ge1/(n+1)$. There is $y_1$ with $\beta_{y_1}<0$; otherwise the point $b$ would be a convex combination of the points of $T_j$, none of which is $b$, against convex position.
Let $\hat y_0=\sum_{c\in B}\kappa_c\hat c$; the $\kappa_c$ are finite. Choose a rational $D>0$ with $|D\beta_{y_0}\kappa_b|\le\frac12$, and put
$$\alpha'_b=\frac{\alpha_b}{1-D\beta_{y_0}\kappa_b},\qquad\alpha'_c=\alpha_c+D\beta_{y_0}\alpha'_b\,\kappa_c\quad(c\in B\setminus b).$$
These are finite, and $\alpha'_b>0$. Moreover
$$\sum_{c\in B}\alpha'_c\hat c=(\alpha_b'-\alpha_b)\hat b+e+D\beta_{y_0}\alpha'_b(\hat y_0-\kappa_b\hat b)=e+D\beta_{y_0}\alpha'_b\,\hat y_0, \tag{4.2}$$
because $\alpha'_b(1-D\beta_{y_0}\kappa_b)=\alpha_b$. Take $h,\lambda$ on $B$ from $\alpha'$. So $\lambda_b=\alpha'_b$, and by 4.1 $\lambda_{y_0}=\beta_{y_0}\alpha'_b$. Put $h_{y_0}=-D$, and $h=0$ at all other points of the blocks. By (4.2), $\sum h_i\lambda_i\hat u_i=e$, so (2.2) holds with rational rows. Let $z^-$ be $1$ at $y_0$ and $y_1$, and $0$ at the rest of $T_j$, on $B$, and on $T_{j'}$ for $j'>j$. Then
$\rho^{j'}\cdot z^-=0$ for $j'>j$ as before, and $\rho^j\cdot z^-=z^-_b-\operatorname{sgn}\beta_{y_0}-\operatorname{sgn}\beta_{y_1}=0-1+1=0$. Extend to $T_{j'}$, $j'<j$. As $h\cdot z^-=-D$: type I.

**Case 4: all $\alpha_b\ge0$, every $T_j$ has a pivot, and no pivot is a $b\in B$ with $\alpha_b>0$.** Take $h,\lambda$ on $B$ from $\alpha$, and $h=0$ on the blocks; (2.2) holds. Let $M_+=\{b\in B:\alpha_b>0\}$, $m=|M_+|$. Then $h$ is the indicator of $M_+$. The support of $\rho^j$ is contained in $T_j\cup\{w_j\}$, which does not meet $M_+$. So the chart has the form II$_m$.
Since $\sum\alpha_b=1$, $m\ge1$. If $m=1$, then $e=\alpha_b\hat b$ for one $b$, so $\alpha_b=1$ and $b=0$, contradicting Lemma 4. So $m\ge2$.

A block without pivot leads to case 1 or 2, hence to type I. If a block has a pivot $x\in B$ and case 4 occurs, then $\alpha_x=0$, so $M_+\subset B\setminus x$ and $m\le n$. $\square$

## 5. A finite pivot always exists

**Lemma 7.** *Let $W$ be a set of $2n+2$ indices of $U\in\mathcal U_N(K)$ which contains a bar-basis. Then there is a partition $W=B\sqcup C$, with $B$ a bar-basis and $|C|=n+1$, such that either*

* *(a) $\sum_{y\in C}\beta_y\hat y=0$ for some $\beta\in K^C$ with $\max|\beta_y|=1$, or*
* *(b) for some $x\in B$, $\hat x=\sum_{y\in C}\beta_y\hat y$ with all $\beta_y$ finite.*

*Proof.* There are finitely many partitions $W=B\sqcup C$ with $B$ a bar-basis, and at least one. If in one of them the vectors $\hat y$, $y\in C$, are linearly dependent over $K$, then (a) holds after scaling. Suppose they are independent in all of them, and choose a partition for which $|\det(\hat y)_{y\in C}|\in K$ is maximal. Write
$$\hat x=\sum_{y\in C}\beta_{xy}\hat y\ \ (x\in B),\qquad\hat y=\sum_{x\in B}\kappa_{yx}\hat x\ \ (y\in C).$$
The $\kappa_{yx}$ are finite. Let $\|x\|=\max_y|\beta_{xy}|$; since $\sum_y\beta_{xy}=1$, $\|x\|\ge1/(n+1)$. If $\|x\|$ is finite for some $x\in B$, then (b) holds. **Suppose that $\|x\|$ is infinite for every $x\in B$.** Let $\beta^*_{xy}\in\mathbb R$ be the standard part of $\beta_{xy}/\|x\|$. Define a directed graph on $B\sqcup C$ by
$$x\to y\iff\beta^*_{xy}\ne0,\qquad y\to x\iff\bar\kappa_{yx}\ne0\qquad(x\in B,\ y\in C).$$
Every vertex has an outgoing arc: $x\in B$, since $|\beta^*_{xy}|=1$ for some $y$; $y\in C$, since the standard part of $\hat y$ is not $0$. So there are directed cycles. Let
$x_1\to y_1\to x_2\to y_2\to\dots\to x_l\to y_l\to x_1$ be a shortest one ($l\ge1$; indices mod $l$). Its vertices are distinct. There are no other arcs among them. An arc $y_j\to x_i$ with $i\not\equiv j+1$ would close the cycle $x_i\to y_i\to\dots\to x_j\to y_j\to x_i$, which omits $x_{j+1}$; an arc $x_j\to y_i$ with $i\ne j$ would close the cycle
$y_i\to x_{i+1}\to\dots\to x_j\to y_i$, which omits $y_j$. Both are shorter.

Let $J=\{x_1,\dots,x_l\}$, $I=\{y_1,\dots,y_l\}$. So each of the real $l\times l$ matrices $(\bar\kappa_{yx})_{y\in I,x\in J}$ and $(\beta^*_{xy})_{x\in J,y\in I}$ has exactly one nonzero entry in each row and each column, and has a nonzero determinant. Hence $\det\kappa[I,J]$ is a unit, and
$$\det\beta[J,I]=\Big(\prod_{j=1}^l\|x_j\|\Big)\cdot\det\big(\beta_{xy}/\|x\|\big)_{x\in J,y\in I}=\Big(\prod_{j=1}^l\|x_j\|\Big)\cdot(\text{unit})$$
is infinite. Put $B'=(B\setminus J)\cup I$ and $C'=(C\setminus I)\cup J$. Expressing the vectors of $B'$ in the basis $B$, and those of $C'$ in the basis $C$, we get
$$|\det(\hat b)_{B'}|=|\det(\hat b)_B|\cdot|\det\kappa[I,J]|,\qquad|\det(\hat y)_{C'}|=|\det(\hat y)_C|\cdot|\det\beta[J,I]|.$$
The first number is a unit, so $B'$ is a bar-basis. The second is larger than $|\det(\hat y)_C|$, contradicting maximality. So some $\|x\|$ is finite. $\square$

## 6. Finitely many charts suffice

**Proposition 8.** *(A) If $N=k(n+1)+s$, $k\ge1$, $1\le s\le n$, then every $U\in\mathcal U_N(K)$ is covered with finite weights by a rational chart of type I. (B) If $N=k(n+1)$, $k\ge2$, then every $U\in\mathcal U_N^\circ(K)$ is covered with finite weights by a rational chart of type I or of type II$_m$ with $2\le m\le n$.*

*Proof.* (A) is Lemma 5. (B): Let $G$ be a bar-basis in $U$ (Lemma 4) and $R$ the set of all indices. Perform $k-2$ times the removal step in the proof of Lemma 5, with $G$ in place of $B$; before each step $|R|\ge3(n+1)$, so $|R\setminus G|\ge2n+2\ge n+2$. This gives blocks $T_1,\dots,T_{k-2}$ with pivots which lie in later blocks or in the remaining set $W$; $|W|=2n+2$ and $W\supset G$.
Apply Lemma 7 to $W$, and put $T_{k-1}=C$: without pivot in case (a), with pivot $x\in B$ in case (b). In both cases $B,T_1,\dots,T_{k-1}$ is a block system: the pivots of $T_1,\dots,T_{k-2}$ lie in later blocks or in $W=B\cup T_{k-1}$. By Lemma 6 we get type I in case (a), and type I or II$_m$ with $2\le m\le n$ in case (b). $\square$

**Corollary 9.** *In each of the situations (A) and (B) there are finitely many rational charts $\mathcal C_1,\dots,\mathcal C_M$, each of type I or (only in (B)) of type II$_m$ with $2\le m\le n$, and an integer $c\geq 1$, such that every real $U\in\mathcal U_N$ (in (A)), respectively every real $U\in\mathcal U_N^\circ$ (in (B)), is covered by some $\mathcal C_s$ with weights $\lambda_i\le c$.*

*Proof.* Let $\mathcal U$ be $\mathcal U_N$ or $\mathcal U_N^\circ$, respectively. For a rational chart $\mathcal C$ and an integer $c\ge1$ let $\Theta_{\mathcal C,c}(U)$ be the statement
$$\exists\lambda_1,\dots,\lambda_N:\ \ 0<\lambda_i\le c\ (1\le i\le N),\quad\sum_i\rho^j_i\lambda_i\hat u_i=0\ (1\le j\le k-1),\quad\sum_ih_i\lambda_i\hat u_i=e .$$
It is one first-order formula in the coordinates of $U$, with rational constants. The pairs $(\mathcal C,c)$ with $\mathcal C$ of an allowed type are countably many; list them as $\pi_1,\pi_2,\dots$ Suppose that for every $\nu\in\mathbb N$ there is $U_\nu\in\mathcal U$ for which $\Theta_{\pi_1},\dots,\Theta_{\pi_\nu}$ all fail. Let $U=[U_\nu]\in(K^n)^N$. Membership in $\mathcal U$ is expressed by a first-order formula (Section 3), so by
Łoś's theorem $U$ belongs to $\mathcal U_N(K)$, respectively $\mathcal U_N^\circ(K)$. By Proposition 8, $\Theta_{\pi_{\nu_0}}(U)$ holds in $K$ for some $\nu_0$; the integer $c$ exists because finitely many finite elements have a common integer bound. By Łoś's theorem again $\Theta_{\pi_{\nu_0}}(U_\nu)$ holds for all $\nu$ in a set belonging to $\mathcal F$. Such a set is infinite, so
it contains some $\nu\ge\nu_0$: a contradiction. Hence there is $\nu$ such that every $U\in\mathcal U$ satisfies one of $\Theta_{\pi_1},\dots,\Theta_{\pi_\nu}$. Take these charts and the largest $c$. $\square$

*Remarks.* (1) $\mathcal U_N^\circ$ is not compact, and no limit polytope is taken: a sequence of polytopes whose facets nearly coincide, or whose combinatorial type jumps in the limit, is one element of $\mathcal U^\circ_N(K)$, and it is this element which gets a chart. (2) Rationality of the charts is what makes their number countable. (3) We may omit charts which cover no real $U$ of the family with weights $\le c$, and
do so. So Lemma 3 applies to all charts below: $\dim P_{\mathcal C_s}=N-k$.

## 7. Placing simplices with 2, …, n vertices in one space (Fejér kernels)

Let $n\ge2$ and $D=2(n-1)$. Write $\operatorname{aff}\Delta_m=\{\delta\in\mathbb R^m:\sum\delta_i=1\}$.

**Lemma 10.** *There are affine maps $W_m:\operatorname{aff}\Delta_m\to\mathbb R^D$ and $f_m:\mathbb R^D\to\operatorname{aff}\Delta_m$ for $2\le m\le n$ such that*

1. $f_m\circ W_m=\mathrm{id}$;
2. *for $m'\ne m$, all coordinates of $f_m$ are positive on $W_{m'}(\Delta_{m'})$;*
3. $f_m(0)=(\frac1m,\dots,\frac1m)$;
4. $|W_m(\delta)|\le\sqrt{n-1}$ *for $\delta\in\Delta_m$;*
5. *with $\ell_m$ the linear part of $f_m$, every coordinate of $\ell_m(b)$ has absolute value at most $|b|$ ($b\in\mathbb R^D$).*

*Proof.* Let $\gamma(t)=(\cos t,\sin t,\cos2t,\sin2t,\dots,\cos(n-1)t,\sin(n-1)t)\in\mathbb R^D$; $|\gamma(t)|^2=n-1$. For $1\le i\le m$ put $t_{m,i}=m+2\pi i/m$. The nodes $t_{m,i}$ and $t_{m',i'}$ with $m\ne m'$ are different modulo $2\pi$: otherwise the nonzero integer $m-m'$ would be a rational multiple of $\pi$. The Fejér kernel is
$$F_m(t)=\frac1{m^2}\Big|\sum_{p=0}^{m-1}e^{\mathrm ipt}\Big|^2=\frac1m+\frac2m\sum_{j=1}^{m-1}\Big(1-\frac jm\Big)\cos jt .$$
It is nonnegative, $F_m(0)=1$, and $F_m(t)=0$ exactly when $e^{\mathrm it}\ne1$ and $e^{\mathrm imt}=1$, that is when $t$ is a multiple of $2\pi/m$ but not of $2\pi$. Define affine functions on $\mathbb R^D$ (the coordinates being named $x_j,x'_j$, $1\le j\le n-1$, in the order of $\cos jt,\sin jt$) by
$$f_{m,i}(x)=\frac1m+\frac2m\sum_{j=1}^{m-1}\Big(1-\frac jm\Big)\big(\cos(jt_{m,i})\,x_j+\sin(jt_{m,i})\,x'_j\big).$$
This makes sense because $m-1\le n-1$. By the addition theorem $f_{m,i}(\gamma(t))=F_m(t-t_{m,i})$. Further $\sum_{i=1}^mf_{m,i}=1$ as affine functions: the constants add up to $1$, and for $0<j<m$
$$\sum_{l=1}^me^{\mathrm ij\,t_{m,l}}=e^{\mathrm ijm}\sum_{l=1}^me^{2\pi\mathrm ijl/m}=0,\qquad\mathrm i=\sqrt{-1},$$
so all coefficients of $x_j$ and $x_j'$ cancel. So $f_m=(f_{m,1},\dots,f_{m,m})$ maps $\mathbb R^D$ into $\operatorname{aff}\Delta_m$. Let $W_m(\delta)=\sum_i\delta_i\gamma(t_{m,i})$.

1. $f_{m,i}(\gamma(t_{m,l}))=F_m(2\pi(l-i)/m)$ is $1$ for $l=i$ and $0$ for $l\ne i$, $1\le i,l\le m$. So $f_mW_m$ fixes the vertices of $\Delta_m$. 2. For $m'\ne m$, $t_{m',l}$ is not congruent to any $t_{m,i'}$, so $t_{m',l}-t_{m,i}$ is not a multiple of $2\pi/m$, and $f_{m,i}(\gamma(t_{m',l}))>0$. An affine function which is positive at the vertices of $W_{m'}(\Delta_{m'})$ is
positive on this set. 3. is clear. 4. follows from convexity of the norm. 5. The coefficient vector of $f_{m,i}$ has norm $\frac2m\big(\sum_{j=1}^{m-1}(1-\frac jm)^2\big)^{1/2}\le\frac2m\sqrt{m-1}\le1$, since $m^2-4(m-1)=(m-2)^2\ge0$. $\square$

For $n=2$ this is just: two antipodal points $\pm\gamma$ of the unit circle and the functions $\frac12(1\pm\gamma\cdot x)$.

By 1., $\ell_m$ has rank $m-1$, so $\dim\ker\ell_m=D-m+1$.

## 8. Moving a cone-like polyhedron

**Lemma 11.** *Let $X$ be a real affine space of dimension $q\ge1$, $F\subset X$ a polyhedron whose recession cone has dimension $q$, $F_0\subset F$ compact, and let $Y$ be a Euclidean space of dimension $q$, $c\in Y$ a unit vector, $\varepsilon>0$, and $L\subset\{x\in Y:c\cdot x<1\}$ compact. Then there is an affine isomorphism $g:X\to Y$ with $g(F)\supset L$ and $g(F_0)\subset B(c,\varepsilon)$.*

*Proof.* Choose $p_0\in F$ and a nonzero vector $v$ in the interior of the recession cone. By an affine isomorphism we may assume $X=Y$, $p_0=0$, $v=-c$. For $y\in Y$ let $y_\perp=y-(c\cdot y)c$. The recession cone is contained in $F$ and contains a ball $B(-c,1/a)$, $a>0$. Hence $F\supset\{y:-c\cdot y\ge a|y_\perp|\}$: if $\tau=-c\cdot y>0$, then $y/\tau=-c+y_\perp/\tau\in B(-c,1/a)$, and if $\tau=0$ then $y=0$.
For $\mu,\eta>0$ let $g(y)=c+\eta\big(\mu(c\cdot y)c+y_\perp\big)$, an affine isomorphism. If $x=g(y)$, then $c\cdot(x-c)=\eta\mu\,c\cdot y$ and $(x-c)_\perp=\eta y_\perp$, so
$$g(F)\supset\{x:-c\cdot(x-c)\ge\mu a|(x-c)_\perp|\}\qquad\text{for every }\eta>0 .$$
On $L$, $-c\cdot(x-c)=1-c\cdot x$ is bounded below by a positive number, and $|(x-c)_\perp|$ is bounded. So $L\subset g(F)$ if $\mu$ is small; fix such a $\mu$. Then $|g(y)-c|\le\eta\,|\mu(c\cdot y)c+y_\perp|$ is at most $\varepsilon$ on the compact set $F_0$ if $\eta$ is small. $\square$

## 9. Gluing

**Proposition 12.** *Let $n\ge2$ and $d\ge2$. Let $\mathcal C_1,\dots,\mathcal C_M$ be charts, $\mathcal C_s$ of size $N_s$ with $k_s$ rows, all with $N_s-k_s=d$, each covering at least one tuple of $\mathcal U_{N_s}$, and each of type I or of type II$_m$ with $2\le m\le n$. If a chart of type II$_m$ occurs, assume $d\ge2n$. Let $c>0$. Then there is a $d$-dimensional polytope $P$ with the following property:
whenever $U\in\mathcal U_{N_s}$ is covered by $\mathcal C_s$ with weights $\le c$, for some $s$, the polytope $Q_U$ is affinely equivalent to a proper section of $P$.*

*Proof.* Repeating a chart if necessary, let $M\ge2$. The objects are chosen in the following order.

*Choice 1: the maps $W_m,f_m$.* If charts of type II occur, let $D=2(n-1)$ and take $W_m,f_m,\ell_m$ from Lemma 10. If not, let $D=0$ and ignore everything which concerns type II. Write $\mathbb R^d=\mathbb R^D\oplus E_0$ orthogonally. Then $\dim E_0=d-D\ge2$. For $x\in\mathbb R^d$ let $x_D$ be its component in $\mathbb R^D$, and put $\tilde f_m(x)=f_m(x_D)$. Let
$$N_m=\ker\ell_m\oplus E_0\ \ (2\le m\le n),\qquad N_1=\mathbb R^d .$$
So $\dim N_m=(D-m+1)+(d-D)=d-m+1$, also for $m=1$. We write $m(s)=m$ if $\mathcal C_s$ is treated as a chart of type II$_m$, and $m(s)=1$ if it is treated as type I.

*Choice 2: unit vectors.* Choose distinct unit vectors $c_1,\dots,c_M\in E_0$. This is possible as $\dim E_0\ge2$. For $s\ne t$, $c_s\cdot c_t<1$.

*Choice 3: $R=2\sqrt{n-1}+2$.*

*Choice 4: $\varepsilon$.* Let $0<\varepsilon<1$ be such that

* (i) $\varepsilon<1-c_s\cdot c_t$ for all $s\ne t$;
* (ii) $\varepsilon$ is at most every coordinate of $f_m(p)$, for all $m\ne m'$ in $\{2,\dots,n\}$ and $p$ a vertex of $W_{m'}(\Delta_{m'})$, and $\varepsilon\le1/n$.

These are finitely many positive bounds, by Lemma 10.2. By Lemma 10.3 and 10.5, (ii) implies
$$f_m(p)+\ell_m(b)\in\Delta_m\quad\text{for }p\in W_{m'}(\Delta_{m'})\cup\{0\},\ m'\ne m,\ b\in\mathbb R^D,\ |b|\le\varepsilon, \tag{9.1}$$
because the coordinates of $\ell_m(b)$ are at least $-\varepsilon$ and add up to $0$.

*Choice 5: compact sets.* For $1\le s\le M$, $m=m(s)$, let
$$L_s=\{y\in N_m:\ |y|\le R,\ \ c_s\cdot y\le\max_{t\ne s}c_s\cdot c_t+\varepsilon\}.$$
It is compact, and contained in $\{c_s\cdot y<1\}$ by (i).

*Choice 6: the maps $\Psi_s$.* Let $c'=(n+1)c+1$. For type I let $F_s=P_{\mathcal C_s}\subset X_s=A_{\mathcal C_s}$. For type II$_m$ write $P_{\mathcal C_s}=\Delta_m\times F_s$, where $F_s$ is the cone $E$ of Section 2.2 and $X_s$ its linear span $\{z:\rho^j\cdot z=0\ \forall j\}\subset\mathbb R^{N_s-m}$; then $A_{\mathcal C_s}=\operatorname{aff}\Delta_m\times X_s$. By Section 2.2 the recession cone of $F_s$ has dimension $\dim X_s=d-m+1=\dim N_m$ in both cases.
Let $F_s^0=F_s\cap\{z:z_i\le c'\ \forall i\}$, a polytope, and
$$P_s^0=P_{\mathcal C_s}\cap\{z:z_i\le c'\ \forall i\}.$$
So $P_s^0=F_s^0$ for type I, and $P_s^0=\Delta_m\times F_s^0$ for type II$_m$, since $c'>1$. Lemma 11 (with $Y=N_m\ni c_s$) gives an affine isomorphism $g_s:X_s\to N_m$ with $g_s(F_s)\supset L_s$ and $g_s(F_s^0)\subset B(c_s,\varepsilon)$. Define $\Psi_s:A_{\mathcal C_s}\to\mathbb R^d$ by
$$\Psi_s=g_s\ \text{ (type I)},\qquad\Psi_s(\delta,z)=W_m(\delta)+g_s(z)\ \text{ (type II}_m).$$

**Step 1.** *$\Psi_s$ is an affine isomorphism onto $\mathbb R^d$, and with $m=m(s)$*
$$\Psi_s(P_{\mathcal C_s})\supset\{x\in\mathbb R^d:\ \tilde f_m(x)\in\Delta_m,\ x-W_m(\tilde f_m(x))\in L_s\}\quad(\text{type II}_m),\qquad\Psi_s(P_{\mathcal C_s})\supset L_s\quad(\text{type I}). \tag{9.2}$$
For type I this is clear. For type II$_m$ let $x=W_m(\delta)+y$ with $\delta\in\operatorname{aff}\Delta_m$, $y\in N_m$. As $y_D\in\ker\ell_m$, $\tilde f_m(x)=f_m(W_m(\delta))+\ell_m(y_D)=\delta$, and $y=x-W_m(\tilde f_m(x))$. So $x$ determines $\delta$ and $y$. Conversely, for any $x\in\mathbb R^d$ put $\delta=\tilde f_m(x)$ and $y=x-W_m(\delta)$; then
$\ell_m(y_D)=f_m(x_D)-f_m(W_m(\delta))=\delta-\delta=0$, so $y\in N_m$. Hence $(\delta,y)\mapsto W_m(\delta)+y$ is an affine isomorphism $\operatorname{aff}\Delta_m\times N_m\to\mathbb R^d$ with inverse $x\mapsto(\tilde f_m(x),x-W_m(\tilde f_m(x)))$. This proves Step 1, since $g_s(F_s)\supset L_s$.

**Step 2.** *$\Psi_t(P_t^0)\subset\Psi_s(P_{\mathcal C_s})$ for all $s,t$.* For $s=t$ this holds since $P_s^0\subset P_{\mathcal C_s}$. Let $s\ne t$, $m=m(s)$, $m'=m(t)$, and let $x\in\Psi_t(P_t^0)$. Then
$$x=v+c_t+b,\qquad b\in N_{m'},\ |b|\le\varepsilon,\qquad v=W_{m'}(\delta),\ \delta\in\Delta_{m'}\ \text{ if }m'\ge2,\quad v=0\ \text{ if }m'=1 .$$
(Here $b=g_t(z)-c_t$, and $c_t\in E_0\subset N_{m'}$.) Also $x_D=v+b_D$ with $|b_D|\le\varepsilon$.

*Simplex inequalities of $\mathcal C_s$*, if $m\ge2$: we show $\tilde f_m(x)\in\Delta_m$.

| type of $\mathcal C_t$ | $\tilde f_m(x)=f_m(v)+\ell_m(b_D)$ |
|---|---|
| II$_{m'}$, $m'=m$ | $b_D\in\ker\ell_m$, so $\tilde f_m(x)=f_m(W_m(\delta))=\delta\in\Delta_m$ exactly |
| II$_{m'}$, $m'\ne m$ | in $\Delta_m$ by (9.1) with $p=W_{m'}(\delta)$ |
| I | in $\Delta_m$ by (9.1) with $p=0$ |

*Cone inequalities of $\mathcal C_s$.* Let $y=x-W_m(\tilde f_m(x))$ if $m\ge2$, and $y=x$ if $m=1$. We show $y\in L_s$. By Step 1, $y\in N_m$. Since $\tilde f_m(x)\in\Delta_m$, Lemma 10.4 gives $|y|\le|v|+|c_t|+|b|+\sqrt{n-1}\le2\sqrt{n-1}+2=R$. The vectors $v$ and $W_m(\tilde f_m(x))$ lie in $\mathbb R^D$, which is orthogonal to $c_s\in E_0$. So
$$c_s\cdot y=c_s\cdot c_t+c_s\cdot b\le c_s\cdot c_t+\varepsilon ,$$
and $y\in L_s$. By (9.2), $x\in\Psi_s(P_{\mathcal C_s})$.

**Step 3: the polytope.** Let
$$P=\operatorname{conv}\bigcup_{s=1}^M\Psi_s(P_s^0)\subset\mathbb R^d .$$
Each $P^0_s$ is bounded, so it is a polytope or empty, and $P$ is a polytope or empty; it is not empty as soon as one $U$ is covered with weights $\le c$ (Step 4). By Step 2 and convexity, $P\subset\Psi_s(P_{\mathcal C_s})$ for every $s$.

**Step 4: the sections.** Let $U\in\mathcal U_{N_s}$ be covered by $\mathcal C_s$ with weights $\lambda_i\le c$, let $\varphi$ be the map of Lemma 3, and $\Phi=\Psi_s\circ\varphi:\mathbb R^n\to\mathbb R^d$, an injective affine map.

* *$\Phi(Q_U)\subset P$:* for $w\in Q_U$, $|w|\le n$ by Lemma 2, so $0\le\lambda_i(1-u_i\cdot w)\le(n+1)c<c'$. Hence $\varphi(w)\in P_s^0$.
* *$\Phi^{-1}(P)\subset Q_U$:* if $\Phi(w)\in P$, then $\Phi(w)\in\Psi_s(P_{\mathcal C_s})$ by Step 3, so $\varphi(w)\in P_{\mathcal C_s}$ ($\Psi_s$ is injective), so $w\in Q_U$ by Lemma 3.
* So $P\cap\Phi(\mathbb R^n)=\Phi(Q_U)$, a section of $P$ affinely equivalent to $Q_U$.
* *It is proper, and $\dim P=d$:* the point $\varphi(0)=\lambda\in A_{\mathcal C_s}$ satisfies $0<\lambda_i\leq c<c'$ for all $i$. So it is interior to $P_s^0$ relative to $A_{\mathcal C_s}$, and $\Phi(0)$ is interior to $\Psi_s(P_s^0)$ in $\mathbb R^d$, hence $\Phi(0)\in\operatorname{int}P$.

If no $U$ is covered with weights $\le c$ by any chart, the stated property is empty and any $d$-polytope will do. $\square$

*Where $d\ge2n$ is used:* only in $\dim E_0\ge2$. A Euclidean space of dimension 1 has only two unit vectors.

## 10. Proof of the Theorem

The lower bound is Proposition 1, which also holds a fortiori for the "at most" form. For the upper bounds it is enough to construct a polytope of dimension $d=\lceil nN/(n+1)\rceil=N-k=kn+s$, since a polytope is a convex body. As $N=r+1\ge n+1$, we have $k\ge1$, and exactly one of the following holds.

| case | $d$ | charts |
|---|---|---|
| $s\ge1$, $k\ge1$ | $kn+s\ge n+1\ge3$ | type I only |
| $s=0$, $k=1$ | $n$ | none needed |
| $s=0$, $k\ge2$ | $kn\ge2n$ | type I and II$_m$, $2\le m\le n$ |

**Case $s\ge1$.** Take the charts and $c$ from Corollary 9 (A). They have size $N$, $k$ rows, and type I, and $N-k=d\ge2$. Proposition 12 gives a $d$-polytope $P$ having every $Q_U$, $U\in\mathcal U_N$, as a proper section. By Lemma 2 (ii) these include all $n$-polytopes with exactly $N$ facets, up to affine equivalence. (†) By Lemma 2 (iii) they include all $n$-polytopes with at most $N$ facets.

**Case $s=0$, $k=1$.** Here $N=n+1$. An $n$-polytope with at most $n+1$ facets is a simplex, and all $n$-simplices are affinely equivalent. An $n$-simplex $P$ is a proper section of itself, and $d=n$.

**Case $s=0$, $k\ge2$.** Take the charts and $c$ from Corollary 9 (B), of size $N$, with $k$ rows, $N-k=d=kn\ge2n$. Proposition 12 gives a $d$-polytope $P$ having every $Q_U$, $U\in\mathcal U^\circ_N$, as a proper section; by Lemma 2 (ii) these are all $n$-polytopes with exactly $N$ facets.
(†) For the "at most" form add further charts: $N-1=(k-1)(n+1)+n$ with $k-1\ge1$ falls under Corollary 9 (A). It gives finitely many charts of size $N-1$ with $k-1$ rows and of type I, which cover all $U\in\mathcal U_{N-1}$, that is, by Lemma 2 (iii), all $n$-polytopes with at most $N-1$ facets. They satisfy $(N-1)-(k-1)=d$ too. Apply Proposition 12 to both families together, with the larger of the two constants $c$. $\blacksquare$

## 11. Relation to the earlier texts of this project

* **Plane case.** For $n=2$ the Theorem gives $\lceil2(r+1)/3\rceil$, the result of [`../kleek22/PROOF.md`](../kleek22/PROOF.md). The proof above includes $n=2$ without change ($D=2$, only type II$_2$ besides type I, two antipodal points of a circle) and does not use the earlier text. That proof is more special: relation rows of the form $z_w+z_b-z_c-z_d$, positivity lemmas for quadrangles and hexagons,
 only charts with a full-dimensional recession cone, and, for $3\nmid N$ and $N=6$, explicit polytopes, which the present proof does not give.
* **Higher $n$.** This text replaces [`../kleek22-high/PROOF.md`](../kleek22-high/PROOF.md), whose gluing put the simplices of different types in orthogonal spaces and left the exceptions $N=k(n+1)$, $2\le k<(n-2)/2$. Section 7 is the gluing of [`../kleek22-high-review/REPORT.md`](../kleek22-high-review/REPORT.md), and Section 9 is written in the order required by
 [`../kleek22-full-review/REPORT.md`](../kleek22-full-review/REPORT.md). The remark at the end of Section 8 of the first text (that the simplex functionals of different types would have to be affinely independent) is false, as Lemma 10 shows.
* **Changes made here.** The lower bound for bodies is proved in full, with gauges at finitely many points. In Lemma 7 only a bar-basis is kept (no Steinitz set). The angles in Lemma 10 are explicit, and condition (ii) on $\varepsilon$ is reduced to finitely many numbers by Lemma 10.5. The "at most" form (†) is new; no referee has seen it.

## 12. What is not claimed

* **Similarity.** Nothing is said about $S^f$ or $\xi^{s,f}$. The maps $\varphi$ of Lemma 3 are not similarities. (Separate drafts: [`../kleek22-sim/PROOF.md`](../kleek22-sim/PROOF.md), [`../kleek22-bodies/PROOF.md`](../kleek22-bodies/PROOF.md).)
* **Vertices instead of facets.** Klee's $A^v,\xi^{a,v}$ are not determined for $n\ge3$.
* **Explicit polytopes.** The proof is not constructive: Corollary 9 gives no list of charts, no bound for their number $M$ or for $c$, hence no bound for the number of facets of $P$. No polytope with the property is written down.
* **Uniqueness.** Nothing is said about how many such polytopes there are, or about their structure or minimal number of facets.
* **Non-proper sections of bodies.** For polytopes the lower bound does not need the word "proper" (Remark in Section 1). For general convex bodies this is not claimed.
* **One polytope for all $r$** does not exist, since the values tend to infinity with $r$.

## 13. Checks

The tests below are samples with exact rational arithmetic; the proof does not depend on them. Infinitesimals are imitated by powers of a very small rational number. Floating point is used only to propose data, which are then checked over $\mathbb Q$.

**Existing scripts.**

| script | what it checks |
|---|---|
| `../kleek22-full-review/check_pivot.py n k count seed` | Lemma 7, and Lemma 6 for *every* finite pivot, on near-degenerate configurations, $s=0$ |
| `../kleek22-full-review/full_glue.py n k copies nI seed [eps]` | Lemma 10 with rational data near the Fejér data, all inequalities of Step 2, all targets proper sections; the optional last argument is a negative control |
| `../kleek22-high-review/ref_fejer.py cert n`, `glue n seed` (needs `ref_glue.py` beside it) | independent test of Lemma 10 and of the gluing |
| `../kleek22-high-review/ref_charts.py`, `ref_glue.py`, `ref_deep.py` | charts, and one explicit 6-polytope with 32 given 3-polytopes with 8 facets as sections (`ref_deep.py` tests a lemma no longer used) |
| `../kleek22-high/check_charts.py`, `check_gluing.py` | the first author's tests; for $s\ge1$ they test Lemma 5; the parts on the old Lemma 4, the old Section 6 and the old gluing are obsolete |

**Rerun for this text**, from unchanged copies (Python 3 with numpy, scipy, python-flint). All passed; the negative control failed as it should.

| command | result |
|---|---|
| `full_glue.py 2 2 3 3 5` | $N=6$, $d=4$: 6 blocks, 180 cross inequalities exact, 6 targets are proper sections |
| `full_glue.py 3 2 3 3 5` | $N=8$, $d=6$: 9 blocks, 576 inequalities, 9 targets |
| `full_glue.py 4 2 2 2 1` | $N=10$, $d=8$: 8 blocks, 560 inequalities, 8 targets |
| `full_glue.py 5 2 2 2 1` | $N=12$, $d=10$: 10 blocks, 1080 inequalities, 10 targets |
| `full_glue.py 7 2 1 2 1` | $N=16$, $d=14$: 8 blocks of types II$_2$–II$_7$, I, I, 896 inequalities, 8 targets |
| `full_glue.py 4 2 2 2 1 3` | negative control, $\varepsilon=3$: reports FAIL |
| `check_pivot.py 2 2 300 1`; `3 2 300 1`; `4 3 40 5` | 640 configurations, 0 failures (types I and II$_2$ occurred) |
| `ref_fejer.py cert 3`; `cert 7`; `glue 3 1` | pass; `glue 3 1`: 6 blocks, 296 block vertices, 6 targets |
| `check_charts.py 3 2 2 100 13`; `3 4 1 30 15` | $s\ge1$: 130 configurations, all type I |

**New script**, for a step which the earlier scripts did not test (Lemma 5 with repeated points, used for (†)): `python3 check_repeat.py n k s count seed` (standard library only) checks (2.2), the size of the weights, the rank, and the vector $z^0$.

| arguments | last line |
|---|---|
| `2 2 2 200 1` | `n=2 N=8: 200 tuples, 400 exact repetitions, every one covered by a rational type I chart  OK` |
| `3 2 3 200 2` | `n=3 N=11: 200 tuples, 517 exact repetitions, …  OK` |
| `3 3 1 100 3` | `n=3 N=13: 100 tuples, 363 exact repetitions, …  OK` |
| `4 2 4 60 4` | `n=4 N=14: 60 tuples, 215 exact repetitions, …  OK` |
| `5 3 5 20 5` | `n=5 N=23: 20 tuples, 134 exact repetitions, …  OK` |

**Not tested by computer:** a complete family of charts for any $(n,N)$ (none is known explicitly); Corollary 9 (it is a pure existence statement); a gluing with charts of the two sizes $N$ and $N-1$ together.

## 14. Credits and priority

* **Klee** (1960): the problem, the functions $A^f$ and $\xi^{a,f}$, and the lower bound $n(r+1)/(n+1)$, also for bodies. **C. Davis** (1953, as quoted by Klee): the upper bound $r$, by the slack embedding which Lemma 3 generalises.
* **Inside this project** all contributions are AI-generated and have not been peer reviewed by a human: (1) the first text on $n\ge3$: charts with free signs, the reduction to a non-archimedean field, the exchange argument of Lemma 7, the block lemma, and the result outside an exceptional family; (2) the first referee: the placement of
 simplices by Fejér kernels (Lemma 10) and the gluing without exceptions; (3) the second referee: a line-by-line check of (2), the precise order of choices, the condition (i) on $\varepsilon$, and a direct argument for the lower bound for bodies. The present text consolidates them, with the changes listed in Section 11, and has not itself been refereed.
* **Read for this text:** K22 with Grünbaum's comments (retyped edition), and Klee's Acta paper in an extracted-text copy obtained earlier in this project (Section 1, Proposition 3.5, Section 4).
* **Not read:** J. Lindenstrauss, *Notes on Klee's paper "Polyhedral sections of convex bodies"*, Israel J. Math. 4 (1966), 235–242; C. Davis, *Remarks on a previous paper*, Michigan J. Math. 2 (1953), 23–25; Z. A. Melzak, *A property of convex pseudopolyhedra*, Canad. Math. Bull. 2 (1959), 31–32; G. C. Shephard, *On a conjecture of Melzak*, Canad. Math. Bull. 7 (1964), 561–563.
 The first is the most likely place for an overlap.
* **Priority is provisional.** The earlier searches in this project (OpenAlex, Crossref, zbMATH Open, arXiv, Zenodo, general web) found no determination of $A^f$ or $\xi^{a,f}$. No new systematic search was made for this text.

## 15. Where a referee should look first

1. **Lemma 7** (Section 5): the shortest cycle has no chords, and the exchange makes $|\det C|$ larger while $B'$ stays a bar-basis. This gives $m\le n$, without which the simplices would need the frequency $n$ in Lemma 10 and two more dimensions.
2. **Lemma 6, case 3, and Corollary 9**: $\alpha_b$ may be infinitesimal but positive, the chart must be rational and the weights finite; then one formula $\Theta_{\mathcal C,c}$ is transferred.
3. **Step 2 of Proposition 12** with the order of choices: for two charts of the same type the simplex inequalities hold with equality allowed, and everything else is absorbed by $\varepsilon$, which is chosen after $W_m,f_m,c_s,R$ and before $L_s,g_s$.

## Remarks added after the review

An independent AI referee rederived every numbered statement of Sections 1–10 and found **no gap and no mathematical
repair**, both for the main theorem (exactly r+1 facets, all 2 ≤ n ≤ r, polytopes and convex bodies) and for the (†)
form (at most r+1 facets) ([report](../kleek22-affine-review/REPORT.md)). This is not human peer review.

1. **Points confirmed.** §0: the quotation, notation and both slips of the retyped page are right (the first slip is
   this text's own inference, the second is Grünbaum's, confirmed by Klee's Acta paper). Lower bound: complete;
   "proper" is needed in the argument for bodies and correctly removed for polytopes. Compactness: in Lemma 6 case 3,
   D depends only on a finite quantity, not on α_b. Lemma 7: correct for every cycle length (the referee built an
   n = 3 configuration whose shortest cycle has length 2, so the general argument is needed). Proposition 12: the
   order of choices is not circular, both ε conditions suffice, equality between same-type charts is allowed;
   properness and dim P = d are proved. The case table is exhaustive. For (†) with r+1 = k(n+1), k ≥ 2, the added
   charts have size N−1, are all of type I and have the same dimension d; Proposition 12 never uses equal chart sizes.
2. **Wording points (none is a mathematical repair; not carried out in the text above).**
   W1 (the referee insists on this one): in Lemma 10 replace "otherwise the nonzero integer m−m′ would be a rational
   multiple of π" by "otherwise m−m′ = 2π(i′/m′ − i/m + q) for some q ∈ ℤ; as m−m′ is a nonzero integer, π would be
   rational". W2: K22 does not say that P is bounded; the proof of Proposition 1 does not use boundedness. W3: in
   Lemma 11 say that F is a nonempty polyhedron. W4: for k = 1 there are no relation rows and no blocks, and in 2.2
   "k" is the number of rows of the chart, which is k−1 for the added charts in (†). W5: in case (†) add
   "(N−1 ≥ n+1 since k ≥ 2)". W6: in Lemma 6 case 3 say why D is an ordinary rational (β_{y₀}κ_b is finite; D does
   not depend on α_b, which may be infinitesimal). W7: attribute the two slips separately. W8: several letters carry
   more than one meaning (K, E, D, B, R, W, L, s, c, F, N_m). W9: §13's "not tested: a gluing with charts of the two
   sizes" is superseded by the referee's `mixed_glue.py`.
3. **The referee's exact tests** (own code; samples only): mixed gluing for (n, N) = (2,6), (2,9), (2,12), (3,8),
   (3,12) with targets of every facet number from n+1 to N (for example one 4-polytope with 16 hexagons, 8
   pentagons, 8 quadrilaterals and 8 triangles as proper sections; negative controls fail as they should); Lemmas
   4–7 and Proposition 8 over ℚ(t) on more than 2,500 near-degenerate tuples; Lemma 10 with θ_m = m certified in ball
   arithmetic for n = 2 to 12. The coordinating session reran `mixed_glue.py 2 2 2 1` (11,664 exact inequalities,
   none violated; all 10 targets proper sections of one 4-polytope) and `lemma10_arb.py 8`.
4. **Weakest step, in the referee's view:** Lemma 7 through Proposition 8 and Corollary 9; the finite chart family
   exists only by compactness, so no computation can confirm it as a whole.
5. **Not checked:** any complete chart family; literature and priority (no search; Lindenstrauss 1966, Davis 1953,
   Melzak 1959, Shephard 1964 unread); Klee's Acta paper beyond its introduction and §4.1–4.2.

## Priority note added on 25 December 2026

A Zenodo deposit dated 24 December 2026 (G. Chambers, *Lean 4 proofs for problems in convex and discrete geometry*,
record 25583937) lists Lean-checked theorems on Klee's K22 that overlap with this text: see the priority notice in
the [index](../README.md). Only the deposit's metadata and results table were read, not its proofs. The results
here were committed on 22–23 December 2026 and should be described as independent and simultaneous, not as the
only source.
