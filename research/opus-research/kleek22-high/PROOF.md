# The least dimension of a polytope with every n-polytope with r+1 facets as a section (Klee's K22, affine case, n ≥ 3)

*AI-generated research draft. It has not been peer reviewed.*

## 0. Source, verdict, statement

**Source.** V. Klee, *Unsolved Problems in Intuitive Geometry* (1960), problem K22, printed p. 56
([2010 transcription, PDF p. 60](https://sites.math.washington.edu/~reu/papers/2010/mark/Unsolved_Problems_In_Intuitive_Geometry.pdf#page=60)):

> "For each pair of integers $n$ and $r$ with $2\le n\le r$, determine the smallest possible dimension $A^f(n,r)$ (resp. $S^f(n,r)$)
> of a convex polyhedron $P$ such that every $n$-dimensional convex polyhedron having $r+1$ maximal faces is affinely
> equivalent (resp. similar) to some proper section of $P$. (By *proper section* of $P$ we mean the intersection of $P$ with a flat which
> intersects the relative interior of $P$.)"

"Polyhedron" means bounded polyhedron (polytope). $\xi^{a,f}(n,r)$ is the same quantity with a convex body in place of $P$, so
$\xi^{a,f}\le A^f$. Klee (*Polyhedral sections of convex bodies*, Acta Math. 103 (1960), Theorem 4.2) proved
$n(r+1)/(n+1)\le\xi^{a,f}(n,r)\le r$, and concluded $\xi^{a,f}(n,r)=r$ for $r<2n+1$. Write $N=r+1$ for the number of facets.

**Verdict: PARTIAL.** The affine case is solved for all $r$ when $n\le6$, and for all $n$ outside an explicit exceptional set, where
two consecutive values remain. The similarity version is not solved (Section 9).

**Theorem.** Let $2\le n\le r$ and $N=r+1$.

* (a) $A^f(n,r)=\xi^{a,f}(n,r)=\lceil n(r+1)/(n+1)\rceil$, except possibly when
 $$N=k(n+1)\quad\text{with}\quad 2\le k<\tfrac{n-2}{2}. \tag{E}$$
 There is no exception with $n\le6$. For $n=7$ and $n=8$ the only exceptions are $N=2(n+1)$.
* (b) In the exceptional cases (E), $kn\le\xi^{a,f}(n,r)\le A^f(n,r)\le kn+1$.

There are no small exceptions: for $n+1\le N\le 2n+1$ (simplices, polytopes with $n+2$ facets, and so on) the formula gives $r$, and for $n=3$, $N=8$ it gives $6$.

**Not claimed.** The value in the cases (E); the smallest is $n=7$, $N=16$ (14 or 15). Nothing new on similarity. The polytopes are not
explicit: compactness gives a finite but unspecified number of facets. The statement concerns polytopes with exactly $r+1$ facets, as in K22.

**Relation to the plane case.** The method extends [`../kleek22/PROOF.md`](../kleek22/PROOF.md) and reproves it. Three things are new.
(1) The signs of the chart data are left free, so no positivity lemma is needed, and non-simple polytopes need no separate treatment.
(2) An exchange argument (Lemmas 3 and 4) replaces the hexagon lemma. (3) A second type of chart, a simplex times a cone, is glued in
extra orthogonal directions. This last step causes the exceptional set.

## 1. Lower bound

Let $P\subset\mathbb R^d$ be a polytope with facet inequalities $a_j\ge0$, having every $n$-polytope with $N$ facets as a proper section up
to affine equivalence. For $U=(u_1,\dots,u_N)\in(\mathbb R^n)^N$ put $Q_U=\{w:u_i\cdot w\le1\ \forall i\}$. The tuples $U$ of $N$ distinct points in convex
position with $0$ in the interior of the convex hull form a nonempty open set $\Omega\subset\mathbb R^{nN}$; for them $Q_U$ is an $n$-polytope with
exactly $N$ facets. For $U\in\Omega$ there is an affine $\varphi:\mathbb R^n\to\mathbb R^d$ with $\varphi^{-1}(P)=Q_U$ and $\varphi(0)\in\operatorname{int}P$ (the section is proper and $0\in\operatorname{int}Q_U$). Each facet of $Q_U$ is cut out by some $a_{j(i)}\circ\varphi\ge0$, so
$1-u_i\cdot w=a_{j(i)}(\varphi(w))/a_{j(i)}(\varphi(0))$. So $U$ is the image of $\varphi$ under one of finitely many smooth
semialgebraic maps, defined on an open subset of the $(n+1)d$-dimensional space of affine maps. Hence $(n+1)d\ge nN$, that is
$A^f(n,r)\ge\lceil nN/(n+1)\rceil$. For $\xi^{a,f}$ this is Klee's Theorem 4.2.

From now on write $N=k(n+1)+s$, $k\ge1$, $0\le s\le n$. Then $\lceil nN/(n+1)\rceil=kn+s=N-k=:d$. We construct polytopes of dimension $d$.

## 2. Charts

A **chart** is a $k\times N$ matrix with real entries, whose rows are $k-1$ *relation rows* $\rho^1,\dots,\rho^{k-1}$ and one row $h$, of rank $k$. Its polyhedron is
$$P_{\mathcal C}=\{z\in\mathbb R^N_{\ge0}:\ \rho^j\cdot z=0\ (j<k),\ h\cdot z=1\}.$$
For $u\in\mathbb R^n$ let $\hat u=(1,u)\in\mathbb R^{n+1}$, and $e=(1,0,\dots,0)=\hat0$. The chart **covers** $U$ **with weights** $\lambda\in\mathbb R^N$, all $\lambda_i>0$, if
$$\sum_i\rho^j_i\lambda_i\hat u_i=0\quad(j<k),\qquad \sum_ih_i\lambda_i\hat u_i=e. \tag{1}$$
Then $\varphi(w)=(\lambda_i(1-u_i\cdot w))_i$ is an affine map from $\mathbb R^n$ into the affine space of $P_{\mathcal C}$ (pair (1) with $(1,-w)$). It satisfies
$\varphi^{-1}(P_{\mathcal C})=Q_U$ and $\varphi(0)=\lambda$ has positive coordinates. It is injective if the $\hat u_i$ span $\mathbb R^{n+1}$. In that case
$P_{\mathcal C}$ has dimension $N-k=d$, since it contains the strictly positive point $\lambda$.

We use two types of chart.

* **Type I** (cone type): there is $z^0\in\mathbb R^N$ with all $z^0_i>0$, $\rho^j\cdot z^0=0$ for all $j$, and $h\cdot z^0=0$. Then the recession cone of $P_{\mathcal C}$ has dimension $d$.
* **Type II$_m$** (product type), $m\ge2$: there is a set $M_+$ of $m$ indices such that $h$ is the indicator of $M_+$ and all relation rows vanish on $M_+$. Then $P_{\mathcal C}=\Delta\times E$, where $\Delta=\{z\in\mathbb R^{M_+}_{\ge0}:\sum z_i=1\}$ is an $(m-1)$-simplex and
 $E=\{z\in\mathbb R_{\ge0}^{N-m}:\rho^j\cdot z=0\}$ is a cone. If the chart covers some $U$, then $E$ contains a strictly positive point and has dimension $d-m+1$.

**Remark (signs are free).** Suppose (1) holds with arbitrary real $\lambda_i$. Replace column $i$ by its product with $\operatorname{sgn}\lambda_i$ and $\lambda_i$ by $|\lambda_i|$. If
$\lambda_i=0$, make column $i$ zero and $\lambda_i=1$. Then (1) holds with positive weights. This is used throughout.

## 3. Reduction to a statement over a non-archimedean field

Every $n$-polytope is affinely equivalent to one with $B(0,1)\subset Q\subset B(0,n)$ (John). Then $Q=Q_U$ with
$$|u_i|\le1,\qquad B(0,1/n)\subset\operatorname{conv}\{u_i\},\qquad u_1,\dots,u_N \text{ distinct and in convex position}. \tag{2}$$
Let $\mathcal N$ be the set of all $U$ with (2).

Let $K$ be a nonprincipal ultrapower of $\mathbb R$ over $\mathbb N$. An element of $K$ is *finite* if its absolute value is below a real number,
*infinitesimal* if it is below every positive real, and a *unit* if it is finite and not infinitesimal. The standard part of a finite $x$ is $\bar x\in\mathbb R$, applied
to vectors coordinatewise. A finite set of finite vectors with linearly independent standard parts is linearly independent over $K$. A
**bar-basis** is a set of $n+1$ of the vectors $\hat u_i$ whose standard parts form a basis of $\mathbb R^{n+1}$. The coordinates of a finite vector in a bar-basis are finite,
and their standard parts are the coordinates of the standard part. We use points and indices interchangeably.

**Proposition 1.** *Let $k\ge1$, $0\le s\le n$, $(k,s)\ne(1,0)$, and let $U\in(K^n)^N$ satisfy (2) over $K$. Then there is a chart with **rational** entries that covers $U$ with **finite**
weights $\lambda_i\in K$, $\lambda_i>0$. If $s\ge1$ it is of type I. If $s=0$ it is of type I or of type II$_m$ with $2\le m\le n-1$.*

This is proved in Sections 4–6.

**Corollary 2.** *There are finitely many rational charts $\mathcal C_1,\dots,\mathcal C_M$ of these types, and a constant $c$, such that every $U\in\mathcal N$ is covered by some $\mathcal C_j$ with weights at most $c$.*

*Proof.* List all pairs (rational chart of an allowed type, positive integer $c$) as $\pi_1,\pi_2,\dots$ Suppose that for every $\nu$ some $U_\nu\in\mathcal N$ is not covered
by any of $\pi_1,\dots,\pi_\nu$ with weights at most the respective $c$. Let $U=[U_\nu]\in(K^n)^N$. By Łoś's theorem $U$ satisfies (2) over $K$. By Proposition 1 it is covered by a rational chart with weights at most some integer $c$; this is a pair $\pi_{\nu_0}$. "$\pi_{\nu_0}$ covers" is one first-order formula with
real parameters, so $\pi_{\nu_0}$ covers $U_\nu$ for a set of $\nu$ in the ultrafilter, in particular for some $\nu\ge\nu_0$. This is a contradiction. $\square$

From (2) over $K$ we get $B(0,1/n)\subset\operatorname{conv}\{\bar u_i\}$ over $\mathbb R$, so
$0\in\operatorname{int}\operatorname{conv}\{\bar u_i\}$ and the $\hat{\bar u}_i$ span $\mathbb R^{n+1}$. The $\bar u_i$ may coincide or lie on common hyperplanes.

## 4. Building a chart; when it has type I

**Removal step.** Let $R$ be a set of points of $U$ and $G\subset R$ with $|R\setminus G|\ge n+2$. Choose $n+2$ points of $R\setminus G$. The corresponding
vectors in $K^{n+1}$ satisfy a nontrivial linear relation. Let $w$ be a point whose coefficient has maximal absolute value, and let $T$ be the set of the
other $n+1$ points. Then
$$\hat w=\sum_{y\in T}\beta_y\hat y,\qquad|\beta_y|\le1. \tag{3}$$
Remove $T$ from $R$. The point $w$ (the *pivot* of $T$) stays, and so does $G$.

**Data.** Suppose the $N$ points are partitioned into

* a bar-basis $B$ ($n+1$ points), a set $S$ of $s$ points, and
* *blocks* $T_1,\dots,T_{k-1}$ of $n+1$ points each, where each $T_j$ carries either (i) a pivot $w_j\in T_{j+1}\cup\dots\cup T_{k-1}\cup B\cup S$ and an identity
 $\hat w_j=\sum_{y\in T_j}\beta^j_y\hat y$ with all $\beta^j_y$ finite, or (ii) a relation $0=\sum_{y\in T_j}\beta^j_y\hat y$ with $\max|\beta_y^j|=1$ and no pivot.

Write $e=\sum_{b\in B}\alpha_b\hat b$; the $\alpha_b$ are finite and $\sum\alpha_b=1$. The relation row $\rho^j$ has entry $-\operatorname{sgn}\beta^j_y$ at $y\in T_j$, entry $1$ at the pivot if there is one, and $0$ elsewhere.

*Weights.* Given positive finite weights on $B\cup S$, define weights on $T_{k-1},\dots,T_1$ in this order: $\lambda_y=|\beta^j_y|\lambda_{w_j}$ in case (i), $\lambda_y=|\beta^j_y|$ in case (ii), and $\lambda_y=1$ if $\beta^j_y=0$. They are positive and finite, and the relation rows satisfy (1). This holds for *any* choice of positive finite weights on $B\cup S$.

*Extension property.* Taking first coordinates in the identities gives $\sum_y\beta^j_y=1$ in case (i) and $\sum_y\beta_y^j=0$ in case (ii). So in case (i) some $\beta^j_y>0$. Therefore: given
values $z\ge0$ on $B\cup S$, and values on some blocks, one can go through the remaining blocks in the order $T_{k-1},\dots,T_1$ and
choose $z\ge0$ on them with $\rho^j\cdot z=0$: put $z_y=z_{w_j}$ for one $y\in T_j$ with $\beta^j_y>0$ and $0$ at the others (all $0$ in case (ii)). $\hfill(4)$

*Criterion.* Suppose $h$ is chosen so that (1) holds with weights $\lambda>0$, and there is $z^-\in\mathbb R^N_{\ge0}$ with $\rho^j\cdot z^-=0$ for all $j$ and $h\cdot z^-<0$. Then the chart has type I. Indeed the system $\{z>0,\ \rho^j\cdot z=0,\ h\cdot z=0\}$ has the solution $|h\cdot z^-|\,\lambda+z^-$ over $K$ (note $h\cdot\lambda=1$, the first coordinate of (1)). It is linear with real coefficients, so it also has a real solution.

*Rank.* The rows are independent. In a vanishing combination the coefficient of $h$ is zero (evaluate at $\lambda$). For the smallest $j$ with nonzero coefficient, only $\rho^j$ is nonzero on $T_j$, because blocks $T_{j'}$ and pivots $w_{j'}$ with $j'>j$ lie outside $T_j$; and $\rho^j$ is not zero on $T_j$.

**Case s ≥ 1.** Take $v\in S$. Write $e+\hat v=\sum_B\alpha'_b\hat b$ with finite $\alpha'_b$. Put $h_v=-1$, $\lambda_v=1$; $h_b=\operatorname{sgn}\alpha'_b$, $\lambda_b=|\alpha'_b|$ (or $h_b=0$, $\lambda_b=1$ if $\alpha_b'=0$); $\lambda=1$ on $S\setminus v$; and $h=0$ on $S\setminus v$ and on all blocks. Then (1) holds. Let $z^-$ be $1$ at $v$, $0$ on the rest of $B\cup S$, extended by (4). Then $h\cdot z^-=-1$: type I.

**Case s = 0.** Without further change, put $h_b=\operatorname{sgn}\alpha_b$ and $\lambda_b=|\alpha_b|$ (or $h_b=0,\lambda_b=1$ if $\alpha_b=0$), and $h=0$ on the blocks.

1. *Some $\alpha_b<0$.* Let $z^-$ be $1$ at $b$, $0$ on $B\setminus b$, extended by (4). Then $h\cdot z^-=-1$: type I.
2. *Some $T_j$ has no pivot* (case (ii)). Since $\sum_y\beta_y=0$, there are $y_0,y_1\in T_j$ with $\beta_{y_0},\beta_{y_1}$ nonzero and of opposite sign. Write
 $e+\lambda_{y_0}\hat y_0=\sum_B\alpha'_b\hat b$, with $\lambda_{y_0}=|\beta_{y_0}|$ (in case (ii) this does not depend on the weights on $B$). Put $h_{y_0}=-1$, and $h_b,\lambda_b$ from $\alpha'_b$ as before. Then (1) holds. Let $z^-$ be $1$ at $y_0$ and $y_1$, $0$ on the rest of $T_j$ and on $B$ and on the other blocks $T_{j'}$ with $j'>j$, extended by (4) to $T_{j'}$ with $j'<j$. Then $\rho^j\cdot z^-=0$ and $h\cdot z^-=-1$: type I.
3. *All $\alpha_b\ge0$, and some $T_j$ has a pivot $b\in B$ with $\alpha_b>0$* ($\alpha_b$ may be infinitesimal). Write $\beta=\beta^j$. As $\sum_y\beta_y=1$, there is $y_0\in T_j$ with $\beta_{y_0}\ge1/(n+1)$. There is also
 $y_1\in T_j$ with $\beta_{y_1}<0$; otherwise the point $b$ is a convex combination of the points of $T_j$, contradicting convex position. Let $\hat y_0=\sum_{c\in B}\kappa_c\hat c$, $\kappa_c$ finite, and choose a rational $D>0$ with $|D\beta_{y_0}\kappa_b|\le\frac12$. Put
 $$\alpha'_b=\frac{\alpha_b}{1-D\beta_{y_0}\kappa_b}>0,\qquad\alpha'_c=\alpha_c+D\beta_{y_0}\alpha'_b\kappa_c\quad(c\in B\setminus b).$$
 These are finite and $\sum_c\alpha'_c\hat c-D\beta_{y_0}\alpha'_b\hat y_0=e$. Take $\lambda_c,h_c$ from $\alpha'_c$ as before (so $\lambda_b=\alpha'_b$, $\lambda_{y_0}=\beta_{y_0}\alpha'_b$) and $h_{y_0}=-D$. Then (1) holds. Let $z^-$ be $1$ at $y_0$ and $y_1$, $0$ on the rest of $T_j$, on $B$ and on $T_{j'}$ for $j'>j$, extended by (4) to $T_{j'}$ with $j'<j$. Then $\rho^j\cdot z^-=-1+1=0$ and $h\cdot z^-=-D$: type I.
4. *All $\alpha_b\ge0$, all $T_j$ have pivots, and no pivot is a $b\in B$ with $\alpha_b>0$.* Let $M_+=\{b:\alpha_b>0\}$. Then $h$ is its indicator and the relation rows vanish on $M_+$: type II$_m$ with $m=|M_+|$. Here $m\ge2$: if $M_+=\{b\}$, then $e=\hat b$, so $b=0$, impossible since $0\in\operatorname{int}\operatorname{conv}U$ and $U$ is in convex position.

All charts obtained have rational entries. Convex position is used only in 3 and at the end of 4.

**Obtaining the data.** For $s\ge1$: let $B$ be any bar-basis; it exists since the $\hat{\bar u}_i$ span. Apply the removal step $k-1$ times with $G=B$. Before each step $|R|\ge2(n+1)+s$, so $|R\setminus B|\ge n+1+s\ge n+2$. At the end $|R|=n+1+s$; put $S=R\setminus B$. This proves Proposition 1 for $s\ge1$.

For $s=0$, $k=1$: $U$ is a simplex, $B=U$, no blocks, and all $\alpha_b>0$. (This case is excluded in Proposition 1. For $N=n+1$ all polytopes are affinely equivalent and $A^f(n,n)=n$ trivially.) So let $s=0$, $k\ge2$ from now on.
By Steinitz's theorem there is $W_0\subset U$ with $|W_0|\le2n$ and $0\in\operatorname{int}\operatorname{conv}\overline{W_0}$. Apply the removal step $k-2$ times with $G=W_0$. Before each step $|R|\ge3(n+1)$, so $|R\setminus W_0|\ge n+3$. There remains a set $W\supset W_0$ with
$$|W|=2n+2,\qquad 0\in\operatorname{int}\operatorname{conv}\overline W. \tag{5}$$
It remains to partition $W=B\cup T_{k-1}$ suitably. The cases 1–4 are then applied to the whole system.

## 5. The exchange lemma

Let $W$ satisfy (5). Consider partitions $W=B\sqcup C$ with $B$ a bar-basis and $|C|=n+1$. There is at least one.

If for one of them the $\hat y$, $y\in C$, are linearly dependent over $K$, take $T_{k-1}=C$ with such a relation, scaled to maximum $1$ and without pivot. Case 1 or 2 of Section 4 gives a type I chart. **So assume that $C$ is a $K$-basis for every such partition.** Among these partitions choose one with $|\det(\hat y)_{y\in C}|$ maximal, and fix it in this section and the next. Write
$$\hat x=\sum_{y\in C}\beta_{xy}\hat y\ (x\in B),\qquad\hat y=\sum_{x\in B}\kappa_{yx}\hat x\ (y\in C),$$
with $\kappa_{yx}$ finite. Let $\|x\|=\max_y|\beta_{xy}|$. Since $\sum_y\beta_{xy}=1$, $\|x\|$ is not infinitesimal. Call $x$ *finite* or *infinite* according to $\|x\|$. Let $\beta^*_{xy}$ be the standard part of $\beta_{xy}/\|x\|$. Define a bipartite digraph $\Gamma$:
$$x\to y\iff\beta^*_{xy}\ne0,\qquad y\to x\iff\bar\kappa_{yx}\ne0 .$$
Every vertex has an out-arc: for $x$ because some $|\beta^*_{xy}|=1$, for $y$ because $\hat{\bar y}\ne0$.

**Lemma 3.** *$\Gamma$ has no directed cycle all of whose vertices in $B$ are infinite. Consequently there is a finite $x\in B$, and every infinite $z\in B$ has a directed path to a finite vertex of $B$.*

*Proof.* Suppose there are such cycles and take a shortest one, $x_1\to y_1\to x_2\to\dots\to y_l\to x_1$. By minimality there are no other arcs of $\Gamma$ among these vertices: a further arc $y_j\to x_m$ ($m\not\equiv j+1$) or $x_j\to y_m$ ($m\ne j$) would close a shorter cycle, again with all $B$-vertices infinite. Let $I=\{y_j\}$, $J=\{x_j\}$. So $\bar\kappa[I,J]$ and $\beta^*[J,I]$ each have exactly one nonzero entry in every row and column. Hence $\det\kappa[I,J]$ is a unit, and
$|\det\beta[J,I]|=\prod_j\|x_j\|\cdot(\text{unit})$ is infinite. Let $B'=B\setminus J\cup I$, $C'=C\setminus I\cup J$. Then $|\det B'|=|\det B||\det\kappa[I,J]|$, so $B'$ is a bar-basis, and $|\det C'|=|\det C||\det\beta[J,I]|>|\det C|$. This contradicts maximality.

Start at any infinite $z$ (or any vertex of $B$) and follow out-arcs. If no finite vertex of $B$ were ever reached, a cycle with infinite $B$-vertices would arise. $\square$

If $x$ is finite, then $T_{k-1}=C$ with pivot $x$ and coefficients $\beta_{xy}$ is an admissible block.

**Lemma 4.** *Suppose $x$ is the only finite vertex of $B$. Let $z\in B\setminus x$, let $z=x_1\to y_1\to x_2\to\dots\to x_l\to y_l\to x_{l+1}=x$ be a shortest path in $\Gamma$, and let $i\in C$ with $\bar\kappa_{iz}\neq0$. Put*
$$J=\{x_1,\dots,x_l,x\},\quad I=\{i,y_1,\dots,y_{l-1}\},\quad M=B\setminus J\cup I,\quad X=W\setminus M .$$
*Then $|M|=n$, and there is $w\in X$ such that $B'=M\cup\{w\}$ is a bar-basis and $\hat w=\sum_{y\in X\setminus w}\gamma_y\hat y$ with all $\gamma_y$ finite.*

So $B'$ together with the block $T_{k-1}=X\setminus w$ with pivot $w$ is again admissible.

*Proof.* The vertices $x_1,\dots,x_l$ are infinite. By Lemma 3, $\bar\kappa_{y_jx_m}=0$ for $m\le j$ (otherwise there is a cycle through $x_m,\dots,x_j$). Since the path is shortest, $\bar\kappa_{y_jx_m}=0$ for $m>j+1$ and $\beta^*_{x_jy_m}=0$ for $m>j$. So
$$\bar\kappa_{y_jx_m}\ne0\iff m=j+1\qquad(1\le j\le l,\ 1\le m\le l+1). \tag{6}$$
In particular no $y_j$ satisfies $\bar\kappa_{y_jx_1}\ne0$, so $i\ne y_j$ for all $j\le l$. Thus $|I|=l$, $|M|=n$, and $x,y_l\in X$.

*The hyperplane of $M$.* In the matrix $\bar\kappa[I,J\setminus x]$, row $y_j$ has its only nonzero entry at $x_{j+1}$ ($j\le l-1$), and row $i$ is nonzero at $x_1$. So the matrix is invertible and $M\cup\{x\}$ is a bar-basis. Let $\theta$ be the linear functional on $\mathbb R^{n+1}$ that vanishes on $\overline{\hat M}$ and has $\theta(\hat{\bar x})=1$. For $j\le l-1$, (6) and $\theta(\hat{\bar y}_j)=0$ give $\theta(\hat{\bar x}_{j+1})=0$. Hence by (6) for $j=l$ (and $\theta=0$ on $B\setminus J$),
$\theta(\hat{\bar y}_l)=\bar\kappa_{y_lx}\neq0$. For $w\in X$, $M\cup\{w\}$ is a bar-basis if and only if $\theta(\hat{\bar w})\ne0$; this holds for $w=x$ and $w=y_l$.

*The relation on $X$.* For $j\in J$ let $r^j\in K^W$ be the coefficient vector of the relation $\|j\|^{-1}(\hat j-\sum_y\beta_{jy}\hat y)=0$. It is finite. Its standard part $\bar r^{x_j}$, $j\le l$, is supported on $C$ and equals $-\beta^*_{x_j\cdot}$ there, while $\bar r^x$ is nonzero at $x$. There is a nonzero $(\tau_j)_{j\in J}\in K^J$ such that $r=\sum_J\tau_jr^j$ vanishes on $I$ ($l$ conditions, $l+1$ unknowns). Scale it so that $\max|\tau_j|=1$. Then $r$ is a relation supported on $X$, finite, with standard part $\bar r=\sum\bar\tau_j\bar r^j$. *Claim: $\bar r(x)\ne0$ or $\bar r(y_l)\neq0$.*
Since $\bar r^{x_j}(x)=0$ for $j\le l$, if $\bar\tau_x\ne0$ then $\bar r(x)\neq0$. Suppose $\bar\tau_x=0$. We know $\bar r^{x_j}(y_m)=0$ for $m>j$ and $\bar r^{x_j}(y_j)\ne0$. If $\bar r(y_l)=0$ then $\bar\tau_{x_l}=0$; then $\bar r(y_{l-1})=0$ (as $y_{l-1}\in I$) gives $\bar\tau_{x_{l-1}}=0$; and so on down to $\bar\tau_{x_1}=0$. So $\bar\tau=0$, contradicting $\max|\tau_j|=1$.

Let $w\in\{x,y_l\}$ with $\bar r(w)\neq0$. Then $B'=M\cup\{w\}$ is a bar-basis, $r(w)$ is a unit and $r$ is finite. Dividing by $-r(w)$ and solving for $\hat w$ gives finite $\gamma_y$. $\square$

## 6. End of the proof of Proposition 1 (s = 0, k ≥ 2): the support has at most n−1 points

Let $e=\sum_B\alpha_b\hat b$ for the fixed partition, and let $x\in B$ be finite. Use the block $C$ with pivot $x$. If case 1, 2 or 3 of Section 4 applies, we have type I. Otherwise case 4 applies, in particular $\alpha_x=0$, so $m\le n$. If $m\le n-1$ we are done. So let $m=n$:
$$\alpha_x=0,\qquad\alpha_b>0\ \ (b\in B\setminus x). \tag{7}$$
If there were another finite $x'\in B$, use the block $C$ with pivot $x'$; since $\alpha_{x'}>0$, case 1, 2 or 3 applies and gives type I. So let $x$ be the only finite vertex, and Lemma 4 applies to every pair $(z,i)$ with $z\in B\setminus x$, $i\in C$, $\bar\kappa_{iz}\ne0$. Each time we get an admissible system with bar-basis $B'=M\cup w$ and pivot $w$ (the earlier blocks $T_1,\dots,T_{k-2}$ are unchanged). If one of these gives type I, or type II$_{m'}$ with $m'\le n-1$, we are done. **Suppose none does.** Then case 4 applies to each of them, with $\alpha'_w=0$ and support of size $n$:
$$e=\sum_{q\in M}a_q\hat q\quad\text{with all }a_q>0. \tag{8}$$

*Claim: $\kappa_{ix}=0$ exactly, for every $i\in C$ such that $\bar\kappa_{iz}\neq0$ for some $z\in B\setminus x$.* Use induction on the length $l$ of a shortest path from $z$ to $x$ in $\Gamma$. Compare the coordinate at $x$, with respect to the $K$-basis $B$, on both sides of (8). The left side has $\alpha_x=0$. The points of $B\setminus J$ contribute $0$. For $1\le j\le l-1$ the point $y_j$ satisfies $\bar\kappa_{y_jx_{j+1}}\ne0$, where $x_{j+1}\ne x$ has distance $l-j<l$ to $x$; so $\kappa_{y_jx}=0$ by induction. Therefore $a_i\kappa_{ix}=0$, and $a_i>0$. This proves the claim (for $l=1$ there are no $y_j$ in $M$).

Let $\chi$ be the coordinate at $x$ with respect to the basis $\overline{\hat B}$ of $\mathbb R^{n+1}$. For $q\in B$, $\chi(\hat{\bar q})\in\{0,1\}$. For $i\in C$ as in the claim, $\chi(\hat{\bar\imath})=0$. For every other $i\in C$, $\hat{\bar\imath}=\bar\kappa_{ix}\hat{\bar x}$, and first coordinates give $\chi(\hat{\bar\imath})=1$. So $\chi\ge0$ on $\overline{\hat W}$ and $\chi(\hat{\bar x})=1$. By (5), $0$ is a convex combination of *all* points of $\overline W$ with positive coefficients, so $e=\sum_{q\in W}\gamma_q\hat{\bar q}$ with $\gamma_q>0$. Hence $0=\bar\alpha_x=\chi(e)\ge\gamma_x>0$, a contradiction. This proves Proposition 1. $\blacksquare$

(For $n=2$ it follows that type I always suffices.)

## 7. Gluing

**Lemma 5.** *Let $F\subset\mathbb R^q$ be a $q$-dimensional polyhedron with $q$-dimensional recession cone, $F_0\subset F$ compact, $c\in\mathbb R^q$ a unit vector (Euclidean norm), $\varepsilon>0$, and $L\subset\{x:c\cdot x<1\}$ compact. There is an affine isomorphism $g$ of $\mathbb R^q$ with $g(F)\supset L$ and $g(F_0)\subset B(c,\varepsilon)$.*

*Proof.* Let $p_0\in F$ and let $v$ be interior to the recession cone. After an affine isomorphism, $p_0=0$, $v=-c$. Then $F\supset\{y:-c\cdot y\ge a|y_\perp|\}$ for some $a>0$, where $y_\perp$ is the component orthogonal to $c$. For $\mu,\nu>0$ let $g(y)=c+\nu(\mu(c\cdot y)c+y_\perp)$. Then $g(F)\supset\{x:-c\cdot(x-c)\ge\mu a|(x-c)_\perp|\}$, independently of $\nu$. On $L$, $-c\cdot(x-c)=1-c\cdot x$ is bounded below by a positive number and $|(x-c)_\perp|$ is bounded, so $L\subset g(F)$ for small $\mu$. Then take $\nu$ small. $\square$

**Proposition 6.** *Let $\mathcal C_1,\dots,\mathcal C_M$, $c$ be as in Corollary 2. Suppose the types that occur are type I and types II$_m$, $m\in\mathcal M$, where*
$$d-\sum_{m\in\mathcal M}(m-1)\ge2. \tag{9}$$
*Then there is a $d$-polytope having every $n$-polytope with $N$ facets as a proper section, up to affine equivalence.*

*Proof.* Decompose orthogonally $\mathbb R^d=\bigoplus_{m\in\mathcal M}V_m\oplus E_0$ with $\dim V_m=m-1$, $\dim E_0\ge2$. Fix in each $V_m$ a simplex $\sigma_m$ with $0\in\operatorname{int}\sigma_m$. For type I put $V_1=\{0\}=\sigma_1$. Choose distinct unit vectors $c_1,\dots,c_M\in E_0$; this is possible because $\dim E_0\ge2$. Let $R_0$ be larger than $\operatorname{diam}\sigma_m$ for all $m$. Let $\varepsilon\in(0,1)$ be such that $B(0,\varepsilon)\cap V_m\subset\sigma_m$ for all $m\in\mathcal M$ and $\varepsilon<1-c_s\cdot c_t$ for all $s\ne t$.

Let $c'=(n+1)c+1$ and let $P_s^0=P_{\mathcal C_s}\cap\{z_i\le c'\ \forall i\}$, a polytope. For chart $s$ of type $m=m(s)$ (with $m=1$ for type I) write $P_{\mathcal C_s}=\Delta_s\times F_s$, where $\Delta_s$ is an $(m-1)$-simplex and $F_s$ is a polyhedron of dimension $d-m+1$ with full-dimensional recession cone ($F_s=P_{\mathcal C_s}$ for type I, the cone $E$ for type II). Then $P^0_s=\Delta_s\times F^0_s$ with $F_s^0$ compact. In $V_m^\perp$, which contains $E_0$, apply Lemma 5 to $F_s$, $F_s^0$, $c_s$, $\varepsilon$ and
$$L_s=\{x\in V_m^\perp:|x|\le 2+nR_0,\ c_s\cdot x\le\max_{t\ne s}c_s\cdot c_t+\varepsilon\}$$
(we may assume $M\ge2$, repeating a chart if necessary).
Together with an affine isomorphism $\Delta_s\to\sigma_m$ this gives an affine isomorphism $\Psi_s$ from the affine hull of $P_{\mathcal C_s}$ onto $\mathbb R^d=V_m\oplus V_m^\perp$ with
$$\Psi_s(P_{\mathcal C_s})\supset\sigma_m\times L_s,\qquad\Psi_s(P^0_s)\subset\sigma_m\times(B(c_s,\varepsilon)\cap V_m^\perp).$$

*Claim: $\Psi_t(P^0_t)\subset\Psi_s(P_{\mathcal C_s})$ for all $s,t$.* For $s=t$ this is clear from $P^0_s\subset P_{\mathcal C_s}$. Let $s\neq t$, $m=m(s)$, $m'=m(t)$, and $x=v+c_t+b$ with $v\in\sigma_{m'}$, $b\in V_{m'}^\perp$, $|b|\le\varepsilon$.
If $m'=m$, the $V_m$-component of $x$ is $v\in\sigma_m$. If $m'\ne m$, it is the $V_m$-component of $b$, which lies in $B(0,\varepsilon)\cap V_m\subset\sigma_m$ (trivial for $m=1$). The $V_m^\perp$-component $x'$ of $x$ has $|x'|\le|x|\le R_0+1+\varepsilon\le2+nR_0$. Since $c_s\in E_0$ is orthogonal to $v$ and to $V_m$, $c_s\cdot x'=c_s\cdot c_t+c_s\cdot b\le c_s\cdot c_t+\varepsilon$. So $x'\in L_s$ and $x\in\sigma_m\times L_s$. This proves the claim.

Let $P=\operatorname{conv}\bigcup_s\Psi_s(P_s^0)$. By the claim, $P\subset\Psi_s(P_{\mathcal C_s})$ for every $s$. Let $Q$ be an $n$-polytope with $N$ facets, normalised so that $Q=Q_U$ with $U\in\mathcal N$ and $Q\subset B(0,n)$. Let $\mathcal C_s$ cover $U$ with weights $\lambda_i\le c$, let $\varphi$ be as in Section 2, and $\Phi=\Psi_s\circ\varphi$. For $w\in Q$, $0\le\lambda_i(1-u_i\cdot w)\le(n+1)c<c'$, so $\varphi(Q)\subset P_s^0$ and $\Phi(Q)\subset P$. Conversely, if $\Phi(w)\in P$ then $\varphi(w)\in P_{\mathcal C_s}$, so $w\in Q$. Thus $P\cap\Phi(\mathbb R^n)=\Phi(Q)$, and $\Phi$ is injective. Finally $\varphi(0)=\lambda$ satisfies $0<\lambda_i<c'$, so $\Phi(0)$ is an interior point of $\Psi_s(P_s^0)$ in $\mathbb R^d$, hence of $P$. So $\dim P=d$ and the section is proper. $\square$

**Proof of the Theorem.** *Case $s\ge1$.* Only type I occurs, $\mathcal M=\emptyset$, and $d=kn+s\ge n+1\geq 2$. So $A^f(n,r)\le d$.

*Case $s=0$, $k=1$.* Then $N=n+1$ and $A^f(n,n)=n$.

*Case $s=0$, $k\ge2$.* Here $\mathcal M\subset\{2,\dots,n-1\}$ and $\sum_{m=2}^{n-1}(m-1)=(n-1)(n-2)/2$, so (9) holds if $2kn\ge(n-1)(n-2)+4=n^2-3n+6$, that is
$$k\ge\frac{n-3}2+\frac3n. \tag{10}$$
If $k\ge\frac{n-2}2$ and $k\ge2$, then (10) holds. For $n\ge6$ this is because $3/n\le1/2$. For $n\le5$ the right side of (10) is at most $2$: it is $1,1,5/4,8/5$ for $n=2,3,4,5$. So the upper bound $d=kn$ holds outside (E). For $n\le6$, $\frac{n-2}2\le2$ and (E) is empty. With Section 1 this proves (a).

*(b).* Let $N=k(n+1)$ and let $Q=Q_U$ with $U\in\mathcal N$. Apply the construction for $s=1$ to the $N+1$ points $(u_1,\dots,u_N,u_{N+1})$ with $u_{N+1}=u_1$. The proof for $s\ge1$ (the removal step, the extension property (4), the case $s\ge1$ of Section 4, Corollary 2 and Proposition 6) uses from (2) only the bounds $|u_i|\le1$ and $B(0,1/n)\subset\operatorname{conv}\{u_i\}$, not distinctness or convex position. So it applies to the family of these $(N+1)$-tuples. It gives a polytope of dimension $kn+1$ having $Q_{(u_1,\dots,u_N,u_1)}=Q_U$ as a proper section for every such $U$. $\blacksquare$

## 8. What remains open, and why

In the cases (E) all of the proof works except (9). The following statement would remove the exception.

**Claim G (unproved).** *Let $W\subset K^n$ satisfy (5) and be in convex position. Then $W=B\sqcup T$ with $B$ a bar-basis, $|T|=n+1$, such that either $T$ is $K$-dependent, or $\hat x$ is a finite combination of $\hat T$ for some $x\in B$ and $e\notin\operatorname{cone}_K(\hat B\setminus\hat x)$.*

Section 6 shows this when $e$ has support of size $n$ in $B$ for the maximal partition. With smaller support the comparison of coordinates in (8) breaks down, because $a_i$ may vanish. For real $U$ (no infinitesimals) Claim G is easy.
Random tests with exact incidences found no counterexample for $n=2,3,4$ (about 8300, 18700 and 7900 configurations; these did not enforce convex position). This is evidence only.

Gluing charts of type II$_m$ with different $m$ in fewer dimensions does not work in the same way: in any gluing in which every block satisfies the inequalities of every other chart, the simplex functionals for different $m$ seem to have to be affinely independent. This is a heuristic remark, not a proved obstruction.

## 9. The similarity version

Nothing new is proved. For orientation: a similarity from $\mathbb R^2$ into $\mathbb R^d$ has $3d-2$ parameters ($d$ for the translation, $1$ for the scale, $2d-3$ for the orthonormal pair), so the count of Section 1 becomes $3d-2\ge2N$. That is $S^f(2,r)\ge2(r+2)/3$, which is the case $n=2$ of Klee's lower bound $n(r+2)/(n+1)$ (Klee 1960, Theorem 4.4). His upper bound is of order $2^n(n+1)(r+1)$. Known values (from Klee's list and Grünbaum's comments there; the original papers were not read): $\xi^{s,f}(2,2)=3$ (Melzak 1959) and $S^f(2,2)>3$ (Shephard 1964).
The chart method does not transfer directly, because the maps $\varphi$ of Section 2 are not similarities.

## 10. Where an error is most likely, and what was checked

1. **Lemmas 3 and 4.** The points to check are: the shortest cycle has no chords (in both directions of arcs); $\bar r\neq0$ at $x$ or $y_l$ in Lemma 4 even when $r$ is dominated by infinite rows.
2. **Section 6**, the exact (not only infinitesimal) vanishing $\kappa_{ix}=0$. It rests on *all* coefficients in (8) being positive, which is where support size $n$ is used.
3. **Proposition 6**, blocks of different product types: each must satisfy the simplex inequalities of the others, and $c_s\perp V_m$ for all $m$. Also case 3 of Section 4, where $\alpha_b$ may be infinitesimal.

Exact-arithmetic tests (sample tests, not part of the proof; Python 3 with numpy and scipy, which are used only to accept test inputs). Rationals with $t=10^{-60}$ imitate $K$:

* `python3 check_charts.py n k s count seed [x]` generates $N=k(n+1)+s$ rational points on the unit sphere, so in convex position, with clusters at several infinitesimal scales, points on common subspheres (coplanar polar points, so non-simple polytopes) and exact positive circuits through $0$. The option `x` aims at the bad case $m=n$. The script follows Sections 4–6 and verifies exactly: (1), positivity and finiteness of the weights, the vector $z^0$ for type I, the product structure and $m\le n-1$ for type II, Lemma 3, and the conclusion of Lemma 4 for every infinite $z$ and every $i$ (with a nearest finite vertex as end of the path).
* `python3 check_gluing.py a b seed` glues $a$ charts of type I and $b$ charts of type II$_2$ for $n=3$, $N=8$ in $\mathbb Q^6$ and verifies exactly that all vertices of all blocks satisfy all inequalities of all charts and that the target sections lie in their blocks.

Results of the runs made (no failure in any of them):

| command | n, N, d | configurations | type I | type II$_2$ | uses of Section 6 (support n) | checks of Lemma 4 |
|---|---|---|---|---|---|---|
| `check_charts.py 3 2 0 1500 11` | 3, 8, 6 | 1500 | 1498 | 2 | 2 | 692 |
| `check_charts.py 3 2 0 1500 12 x` | 3, 8, 6 | 1500 | 1445 | 55 | 65 | 2775 |
| `check_charts.py 3 2 2 200 13` | 3, 10, 8 | 200 | 200 | 0 | – | – |
| `check_charts.py 3 3 0 200 14 x` | 3, 12, 9 | 200 | 197 | 3 | 5 | 316 |
| `check_charts.py 3 4 1 60 15` | 3, 17, 13 | 60 | 60 | 0 | – | – |
| `check_charts.py 4 2 0 100 16 x` | 4, 10, 8 | 100 | 100 | 0 | 1 | 395 |
| `check_charts.py 4 2 0 60 16` | 4, 10, 8 | 60 | 60 | 0 | 0 | 39 |
| `check_charts.py 5 2 0 12 17 x` | 5, 12, 10 | 12 | 12 | 0 | 0 | 92 |
| `check_charts.py 5 2 0 8 18` | 5, 12, 10 | 8 | 8 | 0 | 0 | 12 |
| `check_charts.py 2 3 0 300 19 x` | 2, 9, 6 | 300 | 300 | 0 | 28 | 172 |

`check_gluing.py 8 5 1` prints `d=6: 13 blocks (8 with cone, 5 of product type), 794 block vertices, all containments exact, rounds 6`, and
`check_gluing.py 6 4 2` prints the same kind of line with 10 blocks and 532 vertices.

The tests for $n=5$ are few and never reached the case of Section 6; gluing of two *different* product types ($n\ge4$) was not tested by computer. No independent referee has checked this text yet.

## 11. Literature (December 2026)

Searched: K22 with Grünbaum's comments; Klee 1960 (Theorems 4.2 and 4.4 read); titles of works citing Klee 1960 (OpenAlex); Crossref, zbMATH Open, Zenodo, arXiv, hexagonmath.org and general web searches for polyhedral sections, universal polytopes, K22, and the names Lindenstrauss, Shephard, Melzak.
No determination of $A^f(n,r)$ for $n\ge3$, $r\ge2n+1$, or of $S^f$, was found. Not read: J. Lindenstrauss, *Notes on Klee's paper "Polyhedral sections of convex bodies"* (Israel J. Math. 4 (1966)); C. Davis (1953); G. C. Shephard, *On a conjecture of Melzak* (Canad. Math. Bull. 7 (1964)) and his other 1964 papers; Z. A. Melzak (1959). Priority is therefore provisional.

---

## Remarks added after the review

An independent AI referee rederived every step by hand and found **no gap**: the theorem is correct as stated
([report](../kleek22-high-review/REPORT.md)). This is not human peer review.

1. **Checked.** The formula agrees with Klee's Theorem 4.2 (read in the Acta paper) and with the plane case; the upper
   bound is a polytope. The compactness statement over the non-standard field is proved for all tuples, including
   non-simple and nearly degenerate ones; Łoś's theorem plus countably many (chart, bound) pairs gives finitely many
   charts, and no limit polytope is taken. §4 case 3 with infinitesimal α_b, Lemmas 3 and 4, the exact vanishing in
   §6, Proposition 6 and the dimension counts hold. For n = 5 and 6 the author's gluing needs §6.
2. **Correction.** The second remark of §8 (that the simplex functionals must be affinely independent) is wrong. It is
   marked heuristic there and the theorem does not use it.
3. **Part (b) is apparently not sharp: a proposed removal of the exceptional set.** §3 of the referee's report gives a
   different gluing: for m = 2, …, n the m-vertex simplex is placed at m equally spaced nodes of the trigonometric
   moment curve (cos jt, sin jt), j ≤ n−1, in ℝ^{2(n−1)}, with different offsets for different m, and the Fejér kernels
   centred at the nodes serve as barycentric coordinates (nonnegative, summing to 1, equal to 0 or 1 at the simplex's
   own nodes, positive at the nodes of every other simplex). All product types m ≤ n then fit together in 2n−2
   dimensions, leaving kn − (2n−2) ≥ 2 dimensions for the apexes whenever k ≥ 2. **If correct, this gives
   A^f(n,r) = ξ^{a,f}(n,r) = ⌈n(r+1)/(n+1)⌉ for all 2 ≤ n ≤ r**, and Lemma 4, §6 and Claim G are no longer needed.
   **Status: the referee's own argument, not yet checked by an independent referee.** The coordinating session
   verified its Lemma F by hand (the Fejér identities and positivity) and reran the referee's exact tests (simplex
   placement for n = 3, 4, 7, 9; one gluing for n = 4 with all product types, all eight targets proper sections).
4. **Tests by the referee (exact rationals, own code; samples only).** n = 3, 8 facets: 32 polytopes (hexagonal prisms,
   the octahedron, truncated tetrahedra, the heptagonal pyramid, near-degenerate cases down to 10⁻³⁰) are proper
   sections of one explicit 6-polytope. Charts: 8000 configurations for n = 3, 2300 for n = 4, 1500 for n = 5 (§6 was
   reached once, for n = 5). Lemma 4: paths of length 2 about 900 times; length 3 never occurred. The author's scripts
   reproduce the stated results.
5. **Priority.** No earlier determination found (OpenAlex, Crossref, zbMATH, arXiv, Zenodo, web). Not read:
   Lindenstrauss 1966, Davis 1953, Melzak 1959; Shephard 1964 seen on the publisher's page only.

## Remarks added after the review of the referee's extension

A second independent AI referee checked §3 of the first referee's report (the Fejér-kernel gluing) line by line and
found **no gap** ([report](../kleek22-full-review/REPORT.md)). With it the theorem holds without exceptions:

> **A^f(n,r) = ξ^{a,f}(n,r) = ⌈n(r+1)/(n+1)⌉ for all 2 ≤ n ≤ r.**

This is the affine version only. It is not human peer review.

1. **Lemma F** is correct: the partition of unity holds as affine functions on ℝ^D because the coefficient vectors
   cancel; m = n is allowed (degree n−1 is the top frequency of the curve); n = 2 works; no type II₁ is needed.
2. **Lemma 3 and case 4:** a finite pivot exists for every U satisfying (2) over K, including non-simple and degenerate
   ones; α_x > 0, even infinitesimal, triggers case 3, so case 4 forces α_x = 0 and 2 ≤ m ≤ n; dim F_s = dim N_m =
   d−m+1.
3. **Gluing inequalities:** for two blocks of the same type the simplex inequality holds exactly and can be tight;
   R = 2√(n−1)+2 works and does not depend on ε.
4. **Coverage:** d − D = (k−2)n + 2 ≥ 2 for all k ≥ 2, n ≥ 2; §3 covers the whole case s = 0, k ≥ 2, which strictly
   contains the exceptional set; the remaining cases are s ≥ 1 (type I only) and N = n+1 (trivial).
5. **Wording omissions in §3 (not gaps):** ε < 1 − c_s·c_t is needed (Lemma 5 requires it); the order of choices is
   charts, then θ, W, f, then c_s, then R, then ε, then g_s; Proposition 1 and Corollary 2 must be restated with
   m ≤ n instead of n−1 (their proofs carry over unchanged).
6. **Edits this file would need** (listed in §6 of the second report; not carried out here): replace parts (a), (b)
   and (E) of the theorem by the single formula; change the type range to 2 ≤ m ≤ n; delete Lemma 4, §6, condition
   (10), the proof of (b) and Claim G; insert Lemma F and rewrite Proposition 6 with W_m, f_m, N_m and the two ε
   conditions.
7. **Exact tests by the second referee (own code, rational arithmetic; samples only):** the full gluing passes for
   n = 7 with 16 facets in dimension 14 (8 blocks of types II₂–II₇ and I; also 15 blocks for two seeds), for n = 8
   (18 facets, d = 16) and n = 9 (30 facets, d = 27), and for n = 2 to 6; a negative control with ε too large fails;
   2797 near-degenerate pivot configurations for n = 2 to 7 gave no failure. The coordinating session reran the
   n = 7 test (all 896 cross inequalities exact; all 8 targets proper sections of one 14-polytope).
8. **Not checked:** an explicit complete chart family (compactness gives none); Klee's paper itself in this second
   review; no new priority search was made, so novelty remains provisional.
