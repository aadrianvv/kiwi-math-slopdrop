# The least dimension of a polytope with every convex N-gon as a plane section (Klee's K22, plane case)

*AI-generated research draft. It has not been peer reviewed.*

## 0. Source, verdict, statement

**Source.** V. Klee, *Unsolved Problems in Intuitive Geometry* (1960), problem K22, printed p. 56
([2010 transcription, PDF p. 60](https://sites.math.washington.edu/~reu/papers/2010/mark/Unsolved_Problems_In_Intuitive_Geometry.pdf#page=60)):

> "For each pair of integers $n$ and $r$ with $2\le n\le r$, determine the smallest possible dimension $A^f(n,r)$ (resp. $S^f(n,r)$)
> of a convex polyhedron $P$ such that every $n$-dimensional convex polyhedron having $r+1$ maximal faces is affinely
> equivalent (resp. similar) to some proper section of $P$. (By *proper section* of $P$ we mean the intersection of $P$ with a flat which
> intersects the relative interior of $P$.)"

Klee also defines $\xi^{a,f}(n,r)$, the same quantity with a convex body in place of a polyhedron, and quotes
$n(r+1)/(n+1)\le \xi^{a,f}(n,r)\le A^f(n,r)\le r$ (Klee, *Polyhedral sections of convex bodies*, Acta Math. 103 (1960), Theorem 4.2, and C. Davis).
"Polyhedron" means bounded polyhedron (polytope). We write $N=r+1$ and $d(N)=A^f(2,N-1)$.

**Verdict: SOLVED for $n=2$, affine equivalence, all $N$.**

**Theorem.** $d(N)=A^f(2,N-1)=\xi^{a,f}(2,N-1)=\lceil 2N/3\rceil$ for every $N\ge3$. In particular $d(3k)=2k$ for all $k\ge1$.

The new case is $N=3k$, $k\ge3$. The cases $3\nmid N$ and $N=6$ (value $4$) are in two earlier unrefereed notes of this repository
(`major-open-problems-2026-12-16/geometry/klee-universal-polygon-star-sections.md` and `klee-universal-hexagon-four-polytope.md`);
they are reproved in Sections 2 and 3.

**Not claimed.** Nothing on sections of dimension $n\ge3$, on similarity ($S^f$), or on one polytope serving all $N$.
For $N=3k\ge9$ the polytope is not explicit: a compactness argument gives a finite but unspecified number of facets.

**Idea.** A section of a $2k$-dimensional polytope with $N=3k$ sides is governed by a square linear system for $N$ slack
weights, so one expects finitely many "charts" to be needed, and the question is whether degenerate polygons escape every finite family.
They do not. Every polygon, even one with infinitesimal features, admits a chart whose data are *rational* and whose slack weights are
*finite*. That gives finitely many charts by compactness. The charts can moreover be chosen to be unbounded polyhedra with a full-dimensional recession cone,
which allows them to be glued into one polytope of the same dimension.

## 1. Lower bound

Let $P\subset\mathbb R^d$ be a polytope having every convex $N$-gon as a plane section (proper or not) up to affine equivalence. For an affine
map $\varphi:\mathbb R^2\to\mathbb R^d$ ($3d$ real parameters) such that $\varphi^{-1}(P)$ is an $N$-gon, the $2N$ tuples listing its vertices in cyclic order (either
orientation, any start) are semialgebraic functions of $\varphi$. If $Q\subset\mathbb R^2$ is an $N$-gon, there is an injective $\varphi$ with $\varphi(Q)=P\cap\varphi(\mathbb R^2)$, that is $\varphi^{-1}(P)=Q$.
So the images of these $2N$ semialgebraic maps contain the set of all cyclically ordered vertex tuples of convex $N$-gons, a nonempty open subset of
$\mathbb R^{2N}$. Semialgebraic maps do not raise dimension, so $3d\ge2N$. For general convex bodies the same bound is Klee's Theorem 4.2. $\square$

It remains to construct polytopes of dimension $\lceil2N/3\rceil$. For $N=3$ take a triangle, for $N=4$ a tetrahedron (Davis).

## 2. Slack embedding; the cases $3\nmid N$

**Notation.** Over an ordered field $K$, write $\hat u=(1,u)\in K^3$ for $u\in K^2$ and $e=(1,0,0)$. Points are *in convex position* if each is
an extreme point of their convex hull; then no three are collinear. For four points in convex position with cyclic order $x_1,x_2,x_3,x_4$ there are weights
$\lambda_i>0$, unique up to a common factor, with
$$\lambda_1\hat x_1+\lambda_3\hat x_3=\lambda_2\hat x_2+\lambda_4\hat x_4. \tag{1}$$
Dividing by $\lambda_1+\lambda_3=\lambda_2+\lambda_4$ gives the crossing point of the diagonals.

An $N$-gon with $0$ in its interior is $Q=\{w: u_i\cdot w\le1,\ i=1..N\}$, where the $u_i$ (*polar points*) are in convex position with $0$ in the interior of their hull.

**Slack embedding (Davis).** Let $P=\{z\in\mathbb R^N: z\ge0,\ \sum_i\rho^{(j)}_iz_i=0\ (j=1..m),\ \sum_ih_iz_i=1\}$ and suppose $\lambda_i>0$ satisfy
$$\sum_i\rho_i^{(j)}\lambda_i\hat u_i=0\ (j=1..m),\qquad \sum_ih_i\lambda_i\hat u_i=e. \tag{2}$$
Then $\varphi(w)=(\lambda_i(1-u_i\cdot w))_i$ is an injective affine map of $\mathbb R^2$ into the affine space of the equations, $\varphi^{-1}(P)=Q$, and
$\varphi(0)=\lambda$ has only positive coordinates. (Injective: the $u_i$ span $\mathbb R^2$.)

**Lemma 1.** If $N\ge5$ points of $\mathbb R^2$ are in convex position with $0$ in the interior of their hull, some three of them have $0$ in the interior of their triangle.

*Proof.* Otherwise, triangulating the hull shows that $0$ lies on a segment $[a,c]$ between two of the points; $0\ne a,c$ and $[a,c]$ is not an edge of the hull. On each side of the line $ac$ there is
a point. If $b,d$ are points on different sides, $[b,d]$ meets the line in a point $t$. If $t\neq0$, say $t$ on the ray of $a$, then $0$ lies strictly
between $t$ and $c$ with $t$ strictly between $b$ and $d$, so $0\in\operatorname{int}bcd$. Hence always $t=0$, so $b$, $d$ lie on opposite rays. A ray from $0$ contains
at most one of the points, so there is one point on each side, and $N=4$. $\square$

**Case $3\nmid N$, $N\ge5$.** Put $r=\lfloor(N-4)/3\rfloor$. Take $m_1,m_2,m_3$ from Lemma 1. Among the other $N-3\ge 3r+1$ points choose an anchor $o$ and $r$ disjoint triples; if $a_j,b_j,c_j$
is the $j$-th triple in cyclic order after $o$, use (1) for $o,a_j,b_j,c_j$ with weight $\varepsilon$ at $o$. Give unused points weight $\varepsilon$. For small $\varepsilon>0$ all these weights are small, and positive weights at
$m_1,m_2,m_3$ exist with $\sum\lambda_i\hat u_i=e$. So (2) holds for the fixed polytope
$P=\{z\ge0,\ \sum z_i=1,\ z_o+z_{b_j}-z_{a_j}-z_{c_j}=0\ (j\le r)\}$, of dimension $N-1-r$ (the equations are independent and are solved by the positive vector $(1/N,\dots,1/N)$).
For $N=3k+1$ and $N=3k+2$ this is $2k+1$ and $2k+2$, that is $\lceil2N/3\rceil$. $\square$

## 3. The case $N=6$

Let $P=\{z\in\mathbb R^6_{\ge0}:\sum z_i=1,\ z_3-z_4+z_5-z_6=0\}$, of dimension $4$. Let $u_1,\dots,u_6$ be the polar points in cyclic order, and let $q_{i,i+1}$ be the crossing point of the diagonals of
the other four. By (1) (weights $\frac12$ of the weight of $q$ on each diagonal), (2) is solvable for a suitable labelling as soon as

**Lemma 2.** Every interior point of the hexagon is in the interior of some triangle $u_iu_{i+1}q_{i,i+1}$.

*Proof.* Cut by $L=[u_1,u_4]$ and consider the closed half containing $u_2,u_3$. Let $x=q_{12}=[u_3,u_5]\cap[u_4,u_6]$, $y=q_{23}=[u_4,u_6]\cap[u_5,u_1]$, $z=q_{34}=[u_5,u_1]\cap[u_6,u_2]$. The point $x$ lies strictly on the side of
$u_4$ of the line $u_1u_5$, and both $x,y\in[u_4,u_6]$, so $x$ is strictly between $u_4$ and $y$; likewise $z$ is strictly between $u_1$ and $y$. All three are strictly on the other side of $L$. Let $b_x,b_y$ be the
intersections of $L$ with $[u_2,x],[u_2,y]$ and $c_z,c_y$ those with $[u_3,z],[u_3,y]$. Projecting from $u_2$ and from $u_3$ gives, in the order along $L$ from $u_1$ to $u_4$: $b_y<b_x$ and $c_z<c_y$; also $b_y<c_y$, since
seen from $y$, which is interior to the hexagon and beyond $L$, the points $u_1,u_2,u_3,u_4$ occur in this angular order. The half hexagon is the union of $u_1u_2b_y$, $u_2u_3c_yb_y$, $u_3u_4c_y$, which lie in the triangles $u_1u_2x$, $u_2u_3y$, $u_3u_4z$.
Interior points of the hexagon on $(u_2,b_y)$ and on $(u_3,c_y)$ are interior to the first and third triangle, because $b_y\in(u_1,b_x)$ and $c_y\in(c_z,u_4)$. On $L$ the interiors of the three triangles contain $(u_1,b_x)$, $(b_y,c_y)$, $(c_z,u_4)$, which cover the open segment.
The other half is symmetric. $\square$

So $d(6)=4$. **From here on $N=3k$ with $k\ge3$.**

## 4. Charts and the reduction to one statement over a non-archimedean field

A **chart** consists of rational data: $k-1$ *relations* $z_{w}+z_{b}-z_{c}-z_{d}=0$ on coordinates of $\mathbb R^N$, a linear form $h$, and an integer $C$, such that

* (C1) the relations and $h$ are linearly independent;
* (C2) there is $z^0\in\mathbb R^N$ with all coordinates positive, satisfying the relations and $h(z^0)=0$;
* (C3) the vector $\mathbf 1=(1,\dots,1)$ has $h(\mathbf 1)>0$ (it satisfies the relations automatically).

Its polyhedron $P=\{z\ge0:\text{relations},\ h(z)=1\}$ has dimension $N-k=2k$ and is unbounded.
The chart **covers** $U=(u_1,\dots,u_N)$ if (2) has a solution with $0<\lambda_i<C$ for all $i$.

Every convex polygon has an affine image $Q$ with $B(0,1)\subset Q\subset B(0,2)$ (John). Then its polar points satisfy
$$|u_i|\le1,\qquad B(0,\tfrac12)\subset\operatorname{conv}\{u_1,\dots,u_N\}. \tag{3}$$
Call a cyclically ordered tuple $U$ of points in convex position with (3) *normalised*.

**Proposition 3.** Finitely many charts suffice to cover all normalised real $U$.

*Reduction.* There are countably many charts $\mathcal C_1,\mathcal C_2,\dots$. If the proposition fails, there is for each $n$ a normalised $U^{(n)}$ not covered by $\mathcal C_1,\dots,\mathcal C_n$. Let $K=\mathbb R^{\mathbb N}/\mathcal F$ be an
ultrapower for a nonprincipal ultrafilter $\mathcal F$. It is an ordered field containing $\mathbb R$; an element is *finite* if it is bounded in absolute value by a real, and every finite $x$ has a *standard part* $\bar x\in\mathbb R$ ($x-\bar x$ is infinitesimal). Let $U=[U^{(n)}]\in(K^2)^N$. Its points are in convex position and are finite, and
$B(0,\frac12)\subset\operatorname{conv}\bar U$, because $\max_iu_i\cdot v\ge\frac12$ for every real unit vector $v$. If a single chart $\mathcal C_m$ covers $U$ over $K$, with weights $\lambda=[\lambda^{(n)}]$, then the finitely many equalities and strict inequalities expressing this hold for $\lambda^{(n)}$, $U^{(n)}$ for $\mathcal F$-almost all $n$,
hence for some $n\ge m$: a contradiction. So it suffices to prove

> **Proposition 4.** Let $U$ be a tuple of $N=3k\ge9$ finite points of $K^2$ in convex position, with $0\in\operatorname{int}\operatorname{conv}\bar U$. Then some (real, rational) chart covers $U$ over $K$.

Sections 5 and 6 prove it. Only finite sets of points, rational operations and the order of $K$ are used.

## 5. The hexagon lemma

All points below are finite points of $K^2$ in convex position. $\bar u$ is called the *position* of $u$. Different points can have equal positions. Each position lies on the boundary of the hull $H$ of all positions (take standard parts of unit normals of supporting lines). So if $0\in\operatorname{int}H$, then a ray
from $0$ contains at most one position, a line through $0$ at most two, and no position is $0$.

**Available positions.** For a quadruple $X=\{x_1,..,x_4\}$ normalise the weights in (1) by $\max\lambda_i=1$ and write $\lambda^X$. Let $\operatorname{supp}X=\{x\in X:\bar\lambda^X_x>0\}\neq\emptyset$ and
$A(X)=\operatorname{conv}\{\bar x:x\in\operatorname{supp}X\}$. For real $\gamma\in\mathbb R^X_{\ge0}$ with $\Gamma=\sum\gamma_x\lambda^X_x$ of positive standard part, put $q=\Gamma^{-1}\sum\gamma_x\lambda^X_xx$. It is a finite point.

* (A1) The positions $\bar q$ obtained from rational $\gamma\geq0$ are dense in $A(X)$. For $\gamma=(1,1,1,1)$, $q$ is the crossing point $q_X$ of the diagonals; so $\bar q_X\in A(X)$.
* (A2) Taking standard parts in (1) gives a nontrivial relation $\bar\lambda_1\hat{\bar x}_1+\bar\lambda_3\hat{\bar x}_3=\bar\lambda_2\hat{\bar x}_2+\bar\lambda_4\hat{\bar x}_4$. Consequently: (i) if three of the points have non-collinear positions, the fourth is in $\operatorname{supp}X$.
 (ii) If $v\in X\setminus\operatorname{supp}X$ and the other three have distinct collinear positions, those three form $\operatorname{supp}X$.
 (iii) If $v\in X\setminus\operatorname{supp}X$ and two of the other three have the same position $p$, then $A(X)=\{p\}$ (the third has another position and then weight $0$, or it also has position $p$).
 (iv) If two points of $X$ have position $p$ and the other two have positions affinely independent together with $p$, or one of them has position $p$ and the other not, then $A(X)=\{p\}$.

**Lemma 5 (pivot).** Let $b,c,a,x,y,g$ be six points in convex position with $0$ in the interior of their hull, where $\bar x=\bar y=p$, $0$ lies in the open segment $(p,\bar b)$, and $\bar a,\bar c$ lie strictly on different sides of the line $p\bar b$.
Let $X_1=\{x,y,a,g\}$, $X_2=\{x,y,c,g\}$ and suppose $\bar q_{X_1}=\bar q_{X_2}=p$. Then $0$ is in the interior (over $K$) of the triangle $b\,c\,q_{X_1}$ or of the triangle $b\,a\,q_{X_2}$.

*Proof.* Since $b$ is an extreme point, the other points and interior points of the hull can be ordered by the angle $\theta$ at $b$; the five other points have distinct angles. Choose the orientation with $\theta(c)<\theta(a)$, and names with $\theta(x)<\theta(y)$. By hypothesis $\theta(c)<\theta(x)<\theta(y)<\theta(a)$. If a quadruple has angles
$\theta(s_1)<\dots<\theta(s_4)$, then $b,s_1,\dots,s_4$ is the cyclic order, the diagonals are $s_1s_3$ and $s_2s_4$, and the crossing point has angle strictly between $\theta(s_2)$ and $\theta(s_3)$. We claim $\theta(q_{X_2})<\theta(q_{X_1})$:

| position of $g$ | middle pair of $X_2=\{c,x,y,g\}$ | middle pair of $X_1=\{x,y,a,g\}$ |
|---|---|---|
| $\theta(g)<\theta(x)$ | later of $c,g$; then $x$ | $x,y$ |
| $\theta(x)<\theta(g)<\theta(y)$ | $x,g$ | $g,y$ |
| $\theta(g)>\theta(y)$ | $x,y$ | $y$; then earlier of $a,g$ |

In each row there is a point whose angle separates the two crossing points ($x$, $g$, $y$ respectively).
So $\theta(0)<\theta(q_{X_1})$ or $\theta(0)>\theta(q_{X_2})$. In the first case write $0=\alpha_bb+\alpha_cc+\alpha_qq_{X_1}$ with $\alpha_b+\alpha_c+\alpha_q=1$; this is possible since the positions $\bar b,\bar c,p$ are affinely independent, and the standard parts are $\bar\alpha_c=0$, $\bar\alpha_b,\bar\alpha_q>0$. As
$\theta(c)<\theta(x)<\theta(q_{X_1})$ too (all middle pairs in the last column have angle at least $\theta(x)$), $0$ and $c$ are strictly on the same side of the line $bq_{X_1}$, so $\alpha_c>0$. The second case is symmetric. $\square$

**Lemma 6 (hexagon lemma).** Let $V$ be six finite points in convex position with $0\in\operatorname{int}\operatorname{conv}\bar V$. Then $V$ can be partitioned as $\{m_1\}\cup\{m_2\}\cup X$, $|X|=4$, and there is a rational $\gamma\in\mathbb Q^X_{\ge0}$ with $\bar\Gamma>0$, such that for the corresponding $q$:

* (H1) $\bar m_1,\bar m_2,\bar q$ are affinely independent;
* (H2) $0=\alpha_1m_1+\alpha_2m_2+\alpha_3q$ with $\alpha_1+\alpha_2+\alpha_3=1$ and $\alpha_l>0$ in $K$;
* (H3) at most one $\alpha_l$ is infinitesimal.

*Proof.* Call a structure *robust* if $0\in\operatorname{int}\operatorname{conv}(\bar m_1,\bar m_2,\bar q)$. Robust structures satisfy (H1)–(H3) with no infinitesimal $\alpha_l$. By (A1), a robust structure with $m_1,m_2,X$ exists as soon as $A(X)$ contains a point $s$ with $0\in\operatorname{int}\operatorname{conv}(\bar m_1,\bar m_2,s)$ (an open condition on $s$).
The structures from Lemma 5 satisfy (H1)–(H3) with $\gamma=(1,1,1,1)$.

*Case I: there are $a,b,c\in V$ with $0\in\operatorname{int}\operatorname{conv}(\bar a,\bar b,\bar c)$.* Let $x,y,z$ be the other points. For $v\in\{a,b,c\}$ let $G_v$ be the set of $s\in\mathbb R^2$ with $0\in\operatorname{int}\operatorname{conv}(s,\text{positions of the other two})$, that is, $-s$ is in the open cone spanned by those two positions. Then $\bar v\in G_v$, and
$G_a\cup G_b\cup G_c$ is the plane without the three rays $-\mathbb R_{\ge0}\bar a$, $-\mathbb R_{\geq0}\bar b$, $-\mathbb R_{\ge0}\bar c$. Let $X_v=\{v,x,y,z\}$. If $A(X_v)\cap G_v\ne\emptyset$ for some $v$ there is a robust structure. Suppose not. Then $v\notin\operatorname{supp}X_v$ for each $v$, since $\bar v\in G_v$. By (A2)(i), $\bar x,\bar y,\bar z$ are collinear.

If they are distinct, (A2)(ii) gives $A(X_v)=I:=\operatorname{conv}(\bar x,\bar y,\bar z)$ for all three $v$. The line of $I$ contains three positions, so it does not pass through $0$, and $I$ is not contained in the three rays. So $I$ contains a point of some $G_v$, a contradiction.

If two of them, say (after renaming) $x,y$, have the same position $p$, let $g$ be the third. By (A2)(iii) $A(X_v)=\{p\}$ for all $v$, so $p\notin G_a\cup G_b\cup G_c$, and as $p\neq0$ we may assume $p\in-\mathbb R_{>0}\bar b$. Thus $0\in(p,\bar b)$, and $\bar a,\bar c$ are strictly on different sides of the line $p\bar b$. Moreover $\bar q_{X_a}=\bar q_{X_c}=p$ by (A1). Lemma 5 applies with $X_1=X_a$, $X_2=X_c$.

*Case II: there is no such triple.* As in the proof of Lemma 1, applied to the positions: $0$ is in a closed triangle of a triangulation of $H$, hence on an open segment $(\bar a,\bar c)$ that is not in an edge of $H$; for positions $\bar b,\bar d$ on different sides of the line $\bar a\bar c$ the segment $[\bar b,\bar d]$ must pass through $0$; and a ray from $0$ contains at most one position. So there are exactly four positions, $\bar a,\bar b,\bar c,\bar d$ in cyclic order, with $0\in(\bar a,\bar c)\cap(\bar b,\bar d)$. Any three of them are affinely independent.
Some position, say $\bar a$, is taken by two points $x,y$ of $V$. Let $b,c,d$ now be points of $V$ with the other three positions and let $g$ be the sixth point. Consider
$X_1=\{x,y,d,g\}$ with $\{m_1,m_2\}=\{c,b\}$, and $X_2=\{x,y,b,g\}$ with $\{m_1,m_2\}=\{c,d\}$.

By (A2)(iv), $A(X_1)=\{\bar a\}$ unless $\bar g=\bar d$. If $\bar g=\bar d$, then $A(X_1)$ is $\{\bar a\}$, $\{\bar d\}$ or $[\bar a,\bar d]$. In the last case an interior point $s$ of the segment is in the open cone of $\bar a,\bar d$, so $-s$ is in the open cone of $\bar c,\bar b$, and there is a robust structure. Likewise $A(X_2)=\{\bar a\}$, or there is a robust structure, or $\bar g=\bar b$ and $A(X_2)=\{\bar b\}$.

If $A(X_1)=A(X_2)=\{\bar a\}$, Lemma 5 applies with pivot $c$ (in the role of $b$), $p=\bar a$ and side points $b$, $d$.

Otherwise, by the symmetry exchanging $b$ and $d$, we may assume $\bar g=\bar d$ and $A(\{x,y,d,g\})=\{\bar d\}$. Apply Lemma 5 with pivot $b$, the pair $d,g$ at $p=\bar d$, side points $c$ and $x$, and sixth point $y$. The two quadruples are $\{d,g,x,y\}$, with $A=\{\bar d\}$ by assumption, and $\{d,g,c,y\}$, with positions $\bar d,\bar d,\bar c,\bar a$ and hence $A=\{\bar d\}$ by (A2)(iv). So the hypotheses hold. $\square$

## 6. Proof of Proposition 4

Let $U$ be as in Proposition 4, $N=3k\ge9$.

**Step 1: removing triples.** By the dichotomy in the proof of Lemma 6 (valid for any number of points) there is $F\subset U$ with $|F|\le4$ and $0\in\operatorname{int}\operatorname{conv}\bar F$. Put $U_0=U$. For $j=1,\dots,k-2$ we have $|U_{j-1}|=N-3(j-1)\ge9$. Choose four points of $U_{j-1}\setminus F$, let $w_j$ be one with
the largest weight in their relation (1), let $b_j$ be the opposite one and $c_j,d_j$ the other two. Put $T_j=\{b_j,c_j,d_j\}$ and $U_j=U_{j-1}\setminus T_j$. The $j$-th relation is $z_{w_j}+z_{b_j}-z_{c_j}-z_{d_j}=0$. At the end $V=U_{k-2}$ has six points and contains $F$. Lemma 6 gives $m_1,m_2,X,\gamma,q,\alpha$. The $(k-1)$-st relation is the one of $X$.

**Step 2: weights without perturbation.** Let $\lambda_{m_l}=\alpha_l$ ($l=1,2$) and $\lambda_x=\alpha_3\lambda^X_x/\Gamma$ for $x\in X$. For $j=k-2,\dots,1$ the point $w_j$ is in $U_j$ and has a weight already; define the weights on $T_j$ by (1) with this weight at $w_j$. Let $h_0(z)=z_{m_1}+z_{m_2}+\sum_{x\in X}\gamma_xz_x$. Then all $\lambda_i>0$, all relations hold
in the sense of (2), and $\sum_ih_{0,i}\lambda_i\hat u_i=\alpha_1\hat m_1+\alpha_2\hat m_2+\alpha_3\hat q=e$.
Divide $U$ into three *components*: $m_1$, $m_2$, $X$ are in components 1, 2, 3 and $T_j$ is in the component of $w_j$. For $i$ in component $l$ the quotient $\lambda_i/\alpha_l$ is finite (on $X$ it is at most $1/\Gamma$; on $T_j$ it is at most the quotient at $w_j$, by the choice of $w_j$). Each relation is within one component.

The form $h_0$ is nonnegative on $\mathbb R^N_{\ge0}$, so (C2) fails. This is repaired by a perturbation supported on the first removed triple.

**Step 3: perturbation.** Write $w,b,c,d$ for $w_1,b_1,c_1,d_1$ and let $j$ be their component. For $\eta\in\{-1,0,1\}^{\{w,b,c,d\}}$ and rational $D>0$ let
$h=h_0+D\sum_{i\in\{w,b,c,d\}}\eta_iz_i$, and put $E'=\sum_{i\in\{w,b,c,d\}}\eta_i\frac{\lambda_i}{\alpha_j}\hat u_i$, a finite vector. We always take $\eta_b=0$ and
$$\min(\eta_c,\eta_d)=-1 .\tag{4}$$
Let $\beta_1,\beta_2,\beta_3$ be the linear forms on $K^3$ dual to the basis $\hat m_1,\hat m_2,\hat q$. By (H1) they are finite on finite vectors, and $\beta_l(e)=\alpha_l$.
Look for new weights $\lambda_i'=s_l\lambda_i$ for $i$ in component $l$. The relations stay true, and $\sum h_i\lambda'_i\hat u_i=e$ is equivalent (apply $\beta_1,\beta_2,\beta_3$) to
$$s_l\alpha_l+D\,s_j\alpha_j\,\beta_l(E')=\alpha_l\quad(l=1,2,3).\tag{5}$$
So
$$s_j=\frac1{1+D\beta_j(E')},\qquad s_l=1-\frac{D\,s_j\alpha_j\beta_l(E')}{\alpha_l}\quad(l\ne j).$$
For all sufficiently small real $D$ we have $\frac12\le s_j\le2$. If $\bar\alpha_l>0$ then $s_l\in[\frac12,2]$ for all sufficiently small real $D$. By (H3) at most one index $l=l_0$ has $\alpha_{l_0}$ infinitesimal. If there is none, or if $l_0=j$, take $\eta_c=-1$, $\eta_w=\eta_d=0$. If $l_0\ne j$, choose $\eta$ with (4) such that
$$\beta_{l_0}(E')\le0. \tag{6}$$
This is possible: put $B_i=\frac{\lambda_i}{\alpha_j}\beta_{l_0}(\hat u_i)$ for $i\in\{w,c,d\}$, let $i^*$ maximise $|B_i|$, choose $i'\in\{c,d\}$, $i'\ne i^*$, and set $\eta_{i'}=-1$, $\eta_{i^*}=-\operatorname{sgn}B_{i^*}$, and $\eta=0$ at the other two points. Then $\beta_{l_0}(E')=-B_{i'}-|B_{i^*}|\le0$.
With (6), $s_{l_0}\ge1$, and $s_{l_0}\alpha_{l_0}=\alpha_{l_0}-Ds_j\alpha_j\beta_{l_0}(E')$ is finite.

Thus for a small rational $D\in(0,\frac12)$ all $s_l>0$ and all $s_l\alpha_l$ are finite. Hence all $\lambda_i'=(s_l\alpha_l)(\lambda_i/\alpha_l)$ are positive and finite, and (2) holds.

**Step 4: this is a chart.** The data are rational; take $C$ larger than all $\lambda_i'$. (C3): $h(\mathbf 1)\ge2-3D>0$. (C1): $c_1$ occurs only in the first relation, $c_2$ occurs in the second and not in later ones, and so on, so the relations are independent; $h$ is not a combination of them because they vanish on $\mathbf 1$.
(C2): by (4) let $c'\in\{c,d\}$ with $\eta_{c'}=-1$, and let $z^-$ have coordinate $1$ at $b$ and at $c'$ and $0$ elsewhere. The first relation holds for $z^-$, and the other relations do not involve $T_1$. As $h_0$ does not involve $T_1$ either, $h(z^-)=-D<0$. So $z^0=\mathbf 1+\frac{h(\mathbf 1)}{D}z^-$ satisfies the relations, has positive coordinates, and $h(z^0)=0$.
This proves Proposition 4, hence Proposition 3. $\square$

*(The hypothesis $N\ge9$ is used here: a removed triple is needed.)*

## 7. Gluing finitely many charts into one polytope of dimension $2k$

Let $\mathcal C_1,\dots,\mathcal C_M$ be the charts of Proposition 3, and fix one, $\mathcal C$, with polyhedron $P_{\mathcal C}$ and constant $C$. Let $z^*=\mathbf 1/h(\mathbf 1)$, which lies in the affine space of the equations of $P_{\mathcal C}$. Parametrise this $2k$-dimensional space by $y=(y_0,y')\in\mathbb R\times\mathbb R^{2k-1}$ via $z=z^*+y_0z^0+\sum_{m}y'_mv_m$, where $z^0,v_1,\dots,v_{2k-1}$ is a basis of the
direction space. Then
$$z_i=c_i+a_iy_0+b_i\cdot y',\qquad a_i=z^0_i>0. \tag{7}$$
Let $R>\max(3C,\max_iz_i^*)$ and let $B_{\mathcal C}=\{y:0\le z_i\le R\ \forall i\}$. This is a polytope of dimension $2k$.

If $\mathcal C$ covers the normalised $U$, with polygon $Q\subset B(0,2)$, then $\varphi(Q)\subset B_{\mathcal C}$, because $0\le\lambda_i(1-u_i\cdot w)\le3C$; and $\varphi(0)=\lambda$ is an interior point of $B_{\mathcal C}$.

Choose distinct points $p_1,\dots,p_M$ on the unit sphere of $\mathbb R^{2k}$. For chart number $s$, with $p=p_s$, let $V$ be a linear isometry of $\mathbb R^{2k-1}$ onto $p^\perp$, let $\tau,\rho>0$, and let $T_s(y)=p+\rho(-\tau y_0\,p+Vy')$, an affine isomorphism of $\mathbb R^{2k}$. For $x=T_s(y)$, (7) becomes
$$z_i=c_i+\frac1\rho\Big(\frac{a_i}{\tau}(1-x\cdot p)+b_i\cdot V^{\mathsf T}x\Big). \tag{8}$$
For $x=p_t$, $t\ne s$, we have $1-x\cdot p>0$, so for $\tau=\tau_s$ small the bracket in (8) is positive for all $i$ and all $t\neq s$. Here $c_i=z_i^*>0$. Fix such $\tau_s$ for every $s$. By continuity there is $\delta>0$ such that for all $s\ne t$, all $i$ and all $x\in B(p_t,\delta)$ the bracket for chart $s$ is positive; this does not depend on $\rho$. Finally
choose $\rho_s$ so small that $T_s(B_{\mathcal C_s})\subset B(p_s,\delta)$. Then for each $s$, every block $T_t(B_{\mathcal C_t})$, including $t=s$, lies in all the half-spaces $z_i\ge0$ of chart $s$.

Let $P=\operatorname{conv}\bigcup_sT_s(B_{\mathcal C_s})$, a polytope of dimension $2k$. Given any convex $N$-gon, take its normalised affine image $Q$ and a chart $\mathcal C_s$ covering it. Let $\Phi=T_s\circ\varphi:\mathbb R^2\to\mathbb R^{2k}$ (with $\varphi$ expressed in the coordinate $y$). Then
$\Phi(Q)\subset T_s(B_{\mathcal C_s})\subset P$; conversely $P$ is contained in the half-spaces $z_i\ge0$ of chart $s$, so a point $\Phi(w)\in P$ has $u_i\cdot w\le1$ for all $i$, that is $w\in Q$. Hence $P\cap\Phi(\mathbb R^2)=\Phi(Q)$, and the plane contains the interior point $\Phi(0)$ of $P$. So every convex $N$-gon is affinely equivalent to a proper plane section of $P$, and
$d(3k)\le2k$. With Section 1, $d(3k)=2k$. Since $\lceil2N/3\rceil\le\xi^{a,f}(2,N-1)\le A^f(2,N-1)$, the Theorem follows. $\blacksquare$

## 8. Where an error is most likely, and what was checked

1. **Lemma 6**, in particular the claim that *at most one* $\alpha_l$ is infinitesimal and that (H1) holds, in all cluster patterns. If two were infinitesimal, (6) might be impossible for both.
2. **Step 3**, the sign choice (6) together with (4). The step produces both finite weights and an interior recession direction.
3. **Compactness** (Section 4): all chart data must be real, in fact rational, and independent of the infinitesimal polygon, and only finitely many polynomial conditions may be transferred. The bound $\lambda_i<C$ is part of the definition of covering; without it the blocks in Section 7 could not be truncated.

Checks (tests, not part of the proof):

* `python3 check_charts.py 3000 7`: exact rational arithmetic, $N=9$, 3000 random 9-gons with clustered vertices at scales down to about $10^{-40}$ and $0$ displaced slightly from a crossing of diagonals. For each polygon the script finds a chart of the form of Step 3 with $D\in\{1/8,1/64,1/512\}$, $\gamma\in\{0,1\}^4$, and verifies (2) and the recession condition exactly.
  Expected output: `polygons 3000, failures 0, charts with an almost vanishing barycentric weight 524, largest slack weight used 21.1, smallest consecutive determinant 1.4e-151`.
* `python3 check_gluing.py 3 5` (floating point; numpy and scipy): three charts are glued as in Section 7 into one 6-dimensional polytope, and the sections are compared with the three target 9-gons by linear programming. Expected: `largest support function error over all targets: 1.16e-09` (the exact size may vary).

## 9. Literature searched (December 2026)

Klee's K22 with Grünbaum's comments; Klee 1960 (Theorem 4.2 and the discussion on p. 262, read); titles of the works citing Klee 1960 and Lindenstrauss, *Notes on Klee's paper* (Israel J. Math. 4 (1966)), from OpenAlex; zbMATH Open, Crossref, arXiv, Zenodo, hexagonmath.org and general web searches for universal polytopes, polygon sections and K22.
No determination of $A^f(2,r)$ for $r\geq5$ was found outside this repository. The closest work, A. Padrol and J. Pfeifle, *Polygons as sections of higher-dimensional polytopes* ([arXiv:1404.2443](https://arxiv.org/abs/1404.2443)), writes each $n$-gon as a section of a polytope with few vertices; there the polytope depends on the polygon, so it does not bear on K22.
The full text of Lindenstrauss's paper was not read; from its citations it concerns polyhedral Banach spaces. Priority is therefore provisional.

---

## Remarks added after the review

An independent AI referee rederived every step by hand and found no gap ([report](../kleek22-review/REPORT.md)). Verdict:
**correct** for the lower bound, the cases 3 ∤ N, N = 6, and the new case N = 3k ≥ 9. This is not human peer review. The
referee's remarks, which are part of this document:

- **Quotation.** The 2010 transcription of Klee's list prints "ξ^{a,f}(n,r) = A^f(n,r) ≤ r"; Section 0 above writes "≤"
  for the first sign without saying so. "≤" is surely what is meant (two lines later Klee asks whether
  A^f(2,5) = ξ^{a,f}(2,5)), and Klee 1960 explicitly leaves "4 or 5" open for N = 6.
- **Lower bound for convex bodies.** Section 1 only cites Klee's Theorem 4.2 for general convex bodies; the citation is
  right (the referee read the theorem and its proof, Acta Math. 103, pp. 261–262). A direct argument: the gauge of
  φ⁻¹(K) is locally Lipschitz in the 3d parameters of φ, on N-gons the vertex tuple is locally Lipschitz in the
  Hausdorff metric, Lipschitz maps do not raise Hausdorff dimension, and the convex N-gons with 0 in the interior form a
  nonempty open subset of R^{2N}; so 3d ≥ 2N.
- **Section 4.** Each chart condition is a finite polynomial system, so the transfer is legitimate; the bound λ_i < C is
  not needed for the transfer, only for the truncation in Section 7.
- **Lemma 6.** The case analysis is complete, including coinciding and collinear standard parts; "at most one
  infinitesimal weight" holds in every case.
- **Section 6.** The sign choice (6) is always compatible with (4). The case l₀ = j needs no sign condition, because
  α_j/α_l is then infinitesimal for l ≠ j. For N = 6 the chart method fails at (C2), as it must (the value there is 4,
  not below), and the method never gives a dimension below 2k.
- **Section 7.** Every block lies in the half-spaces z_i ≥ 0 of every chart; other blocks may meet the cutting plane,
  but only inside the target polygon.
- **Tests** (the referee's own code, exact rationals, following the construction of the proof; sample tests, not proof):
  2000 degenerate hexagons all realised by the 4-polytope; Lemma 6 with 0 failures in 1500; charts with 0 failures on
  2500 9-gons, 400 12-gons and 200 15-gons, with the same slack bounds when the simulated infinitesimal is 10⁻¹² or
  10⁻³⁰; exact gluing checks in R⁶ with 4 and 5 charts. The coordinating session reran smaller samples of each mode
  (0 failures).
- **Priority (provisional).** No earlier determination found (OpenAlex citing works by title, Crossref, zbMATH Open,
  arXiv, Zenodo, hexagonmath.org, web). Padrol–Pfeifle (arXiv:1404.2443) let the polytope depend on the polygon, so
  there is no conflict (abstract and introduction read, rest keyword-searched). **Not read:** J. Lindenstrauss, "Notes
  on Klee's paper *Polyhedral sections of convex bodies*" (Israel J. Math. 4 (1966)), which is paywalled and should be
  read before any novelty claim; C. Davis 1953; Shephard 1964; Melzak.
- **Not checked:** the two earlier notes beyond their openings (their results are reproved above); an explicit complete
  set of charts for N = 9.

## Priority note added on 25 December 2026

A Zenodo deposit dated 24 December 2026 (G. Chambers, *Lean 4 proofs for problems in convex and discrete geometry*,
record 25583937) lists Lean-checked theorems on Klee's K22 that overlap with this text: see the priority notice in
the [index](../README.md). Only the deposit's metadata and results table were read, not its proofs. The results
here were committed on 22–23 December 2026 and should be described as independent and simultaneous, not as the
only source.
