# Natural affine reconstruction from middle stresses in every even dimension

> **Verification campaign (2026-12):** VERIFIED (internal review) — [report](../../review/reports/r420.md). This is not peer review. **Full Lean 4 verification:** [exact natural-coordinate theorems and replay](../../formalization/R420-SCOPE.md).

This proof is independent of generic-parameter statements and includes dimension four; the shorter [four-dimensional argument](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/7cd969449ea50530b93ed2b1849978f172010ac2/research/nevo-missing-faces-rigidity/KALAI.md) uses the same lifting principle but a different route to the algebra of invisible forms.

**Theorem.** Let $s\ge2$, $d=2s$, and let $P$ be a convex simplicial $d$-polytope with vertices $p_1,\ldots,p_n$ in their given coordinates. Suppose every missing face of its boundary (an inclusion-minimal nonface) has dimension at most $s$. Then its affine $s$-stresses determine its affine dependencies:
$$
 S^a_1(P)=\operatorname{span}\{\partial^\alpha \omega:
             \omega\in S^a_s(P),\ |\alpha|=s-1\}.             \tag{1}
$$
Consequently they determine the labeled configuration up to affine equivalence. There is **no genericity requirement**.

This is the boundary case $d=2i$ of [Novik–Zheng, Conjecture 1.2(2)](https://arxiv.org/pdf/2208.06693#page=3); [Murai–Novik–Zheng, Theorem 3.1](https://arxiv.org/pdf/2306.09816#page=2) already proves the stronger all-lower-orders conclusion when $d>2i$. In dimension four (1) answers the remaining case of Kalai's affine-type conjecture: the no-missing-tetrahedron condition allows a missing face on five vertices only for a simplex, by ridge connectivity, and a simplex is determined by its dimension. For generic coordinates in dimension four see [Cruickshank–Jackson–Tanigawa, Theorem 8.4](https://arxiv.org/pdf/2204.02503#page=44). In the middle dimension we assert only the **order-one** conclusion, not recovery of every lower stress space; that stronger statement is false for all $s\ge3$ by [Novik–Zheng, §6](https://arxiv.org/pdf/2604.16905#page=17).

**Outline.** We first turn the invisible linear forms into an algebra modulo the angular parameters. The key is to symmetrize a defect of multiplication twice, once using vertex links and once using a commutator. Varying the interior origin lifts the quadratic relations to fixed quadrics in the full space of invisible forms. They cut out a variety of minimal degree. Smooth tangent spaces recover stars; the only possible separation left by the geometry would come from a hyperplane section, ruled out by the generalized lower bound theorem.

## 1. An arbitrary interior origin

Write $\Delta=\partial P$, $R=\mathbb R[\Delta]$, and $V=R_1$ with basis $X_v$ indexed by the vertices. Put $\ell=\sum_v X_v$, $p^{(j)}=\sum_v (p_v)_j X_v$. For $o\in\operatorname{int}P$ set
$$
 \theta_j=p^{(j)}-o_j\ell,\quad U_o=\langle\theta_1,\ldots,\theta_d\rangle,
 \quad A=R/(U_o),\qquad B=A/(\ell).
$$
The algebra $B$ does not depend on $o$. Define
$$
 L=\{x\in V:x B_{s-1}=0\text{ in } B_s\},\qquad K=L/U_o.
$$
Write $T=A_1$, $E=A_{s-1}$, $m=s-1$. Thus
$$
 K=\{x\in T:x E\subseteq\ell E\}.                            \tag{2}
$$
Our aim is $\dim L=d+1$. Indeed the graded dual of $B$ is the affine stress space in polynomial form: the factorial-weighted differential pairing imposes the nonface equations and the linear differential equations from $p^{(j)}$ and $\ell$. This is the inverse-system interpretation of [Murai–Novik–Zheng, §2](https://arxiv.org/pdf/2306.09816). Hence (1) is dual to injectivity of multiplication $B_1\to\operatorname{Hom}(B_{s-1},B_s)$, since monomials span $B_{s-1}$. This is exactly the desired dimension, the $d+1$ augmented coordinate rows being independent and in $L$. Their span determines the affine type by taking the annihilator of the affine dependencies.

The parameters restrict to a basis on each facet, so form a regular sequence since $R$ is Cohen–Macaulay. The ring $A$ is Artinian Gorenstein of socle degree $2s$; write $\deg$ for a socle identification. We use
$$
 \ell^2:E\xrightarrow{\sim} A_{s+1},\qquad
 \langle c,c'\rangle=\deg(cc')\text{ definite on }D=\ker(\ell:A_s\to A_{s+1}).
 \tag{3}
$$
These are hard Lefschetz and the primitive Hodge–Riemann relations on the simplicial normal fan of the polar of $P-o$ (McMullen–Timorin; see [Karu, Theorems 0.1–0.2 and §2.1](https://arxiv.org/pdf/math/0112087#page=2), grading divided by two). The variables are the piecewise linear functions dual to the ray generators $p_v-o$, taken modulo global linear functions; $\ell$ is the strictly convex support function of the polar. Thus $A_s=\ell E\oplus D$ orthogonally. We also use injectivity of multiplication by $\ell$ on $T$.

For $t\in T$ put
$$
 H(a,b)=\deg(\ell^2ab),\qquad
 \ell^2 M_t a=\ell t a,\qquad Q_t a=t a-\ell M_t a
 \quad(a,b\in E).
$$
Every $M_t$ is self-adjoint for the nondegenerate form $H$ and $Q_t$ maps into $D$. For a vertex $v$ we have
$$
 \ker M_{X_v}=\ker(X_v:E\to A_s).                            \tag{4}
$$
In fact, restrict to the star of the ray $v$, eliminating $X_v$ by a parameter nonzero there. This gives a surjection onto the parameter quotient for the link, with the other parameters from linear forms vanishing on $p_v-o$. The quotient fan is the normal fan of the corresponding facet of the polar and $\ell$ restricts to a strictly convex class. The form $\deg(\ell X_v a b)$ is a nonzero multiple of the corresponding link pairing on the restrictions: multiplication by $X_v$ kills monomials outside the star, and the induced top degree functional is nonzero on a facet of the link by the facet monomial in $A$. The pairing on the link is nondegenerate by hard Lefschetz in socle degree $2s-1$, with $\ell$ taking degree $s-1$ isomorphically to degree $s$. Thus membership in $\ker M_{X_v}$ implies zero restriction, which implies annihilation by $X_v$ because multiplication by $X_v$ factors through the restriction. The reverse implication is immediate.

## 2. Closing the invisible forms under multiplication

Fix $x\in K$ and set $F=M_x$. By (2)–(3),
$$
 \ell F a=xa,\qquad F(\ell c)=xc,\qquad [F,M_t]=0
 \quad (a\in E,\ c\in A_{m-1},\ t\in T).                       \tag{5}
$$
For the commutation, pairing either product against $b$ gives $\deg(xtab)$.

**First symmetrization.** On products of $s$ linear forms put
$$
 \mathcal T(t_1\cdots t_s)=\sum_{j=1}^s t_j F\Big(\prod_{i\ne j}t_i\Big).
$$
This defines a map $A_s\to A_s$. The formula is symmetric multilinear on $T$ and so respects the linear parameters. For a nonface monomial each complementary product belongs to the kernel of multiplication by the omitted vertex. This kernel is preserved by $F$ by (4)–(5), so every term vanishes. Moreover $\mathcal T(\ell a)=s x a\in\ell E$ by (5). Since $x t^m\in\ell E$ for all $t\in T$,
$$
 \mathcal T(x t^m)= x F(t^m)+m t F(x t^{m-1})\in\ell E.
$$
The first summand belongs to $\ell E$ by (2). Consequently
$$
 Q_t F(x t^{m-1})=0 .                                       \tag{6}
$$

**Second symmetrization.** For $y,b\in E$ and $t,u\in T$,
$$
 \langle Q_t y,Q_u b\rangle=\deg(tu y b)-H(M_t y,M_u b).
 \tag{7}
$$
Thus this expression is symmetric in $t,u$ for every $b$ if and only if $[M_t,M_u]y=0$. For $c\in A_{m-1}$, $Q_t(xc)=0$ for every $t$ by (2), so all commutators kill $xc$. By (5) they also kill $y=F(xc)$. For this $y$, the expression in (7) is therefore symmetric in all $s+1$ linear slots of $t,u,b$: it is symmetric in $t,u$, and it equals $\deg((Q_t y)u b)$, symmetric in all slots outside $t$.

For variable $v,w\in T$ consider
$$
 f(v,w)=\langle Q_w F(x v^{m-1}),Q_w(w^m)\rangle .
$$
It has bidegree $(m-1,s+1)$, and $(v\cdot\partial_w)f=0$: by the full symmetry each differentiated slot can be put in the first position, where (6) applies. A polynomial of bidegree $(a,b)$ with $a<b$ killed by $v\cdot\partial_w$ is zero. Indeed for the positive inner product with monomials orthogonal and squared norms equal to the multi-index factorials, $U=v\cdot\partial_w$ and $V'=w\cdot\partial_v$ are adjoints and $[U,V']$ acts by $a-b$. Pairing with a vector killed by $U$ gives $\|V'f\|^2=(a-b)\|f\|^2$.

Thus $f=0$. Polarize first in $w$, then in $v$, using symmetry and the spanning of each graded piece by products. It follows that
$$
 \langle Q_t F(x c),Q_u b\rangle=0
 \qquad(c\in A_{m-1},\ b\in E,\ t,u\in T).
$$
The $Q_u b$ span $D$ as the projections of the spanning products $u b$. Hence $Q_t F(x c)=0$. By (5) and $M_t(xc)=F(tc)$ this says
$$
 \ell F^2(tc)=t F(x c)\qquad(t\in T,\ c\in A_{m-1}).          \tag{8}
$$

**Descending to degree one.** The functional
$$
 (a,b,u)\longmapsto \deg(\ell F^2(a)b u)\qquad
 (a,b\in E,\ u\in T)
$$
is symmetric in the $2s-1$ linear slots. Indeed one can move $F^2$ from $a$ to $b$ by commutation with $M_u$ and self-adjointness. All slots outside either block can be interchanged, and the free slot $u$ connects the blocks. This functional factors through $A_{2s-1}$. To see this, write $a=t c$; by (8) it can be evaluated as $\deg(F(xc)t b u)$. There are $s+1$ free slots in $t,b,u$. By symmetry every generating relation of the face ring can be placed entirely there, by the bound on missing faces. The parameter relations were already imposed.

Perfect pairing now gives $z\in T$ such that
$$
 \deg(\ell F^2(a)b u)=\deg(z a b u).
$$
As $b u$ spans $A_s$, this gives $\ell F^2(a)=za$ for every $a$. Thus $z\in K$, $F^2=M_z$, and $x^2=\ell z$ in $A_2$: their difference annihilates $E$ by (5), hence also $A_{2s-2}$ by generation, and we use perfect pairing.

By polarization and commutation, for every $x,y\in K$ there is a unique $x*y\in K$ with
$$
 x y=\ell(x*y)\text{ in } A_2,\qquad M_{x*y}=M_x M_y.          \tag{9}
$$
Here uniqueness uses injectivity of $\ell$ on $T$. Also $x\mapsto M_x$ on $K$ is injective: if $x E=0$, perfect pairing gives $x=0$. Hence $*$ is a commutative associative product with unit $\ell$. We do **not** assume it semisimple. All this holds at every interior origin.

## 3. The quadrics lift when we move the origin

Put $r=\dim L-d=\dim K$ and suppose $r>1$. Complete $p^{(1)},\ldots,p^{(d)},\ell$ to a basis of $L$ by $z_1,\ldots,z_{r-1}$. The images of $\ell,z_1,\ldots,z_{r-1}$ are a basis of $K$ at every origin. Let $J=\ker(\operatorname{Sym}^2 L\to R_2)$, a **fixed** space of quadrics before imposing any parameters. For each interior $o$ we claim that
$$
 J\longrightarrow \operatorname{Sym}^2(L/U_o)
 \text{ maps isomorphically onto }
 \operatorname{span}\{z_i z_j-\ell(z_i*z_j):1\le i\le j<r\}.
 \tag{10}
$$
Indeed by (9) the indicated space is the kernel of multiplication into $A_2$ on formal symmetric products of $K$, since $\ell K$ has dimension $r$. This proves containment. If a quadric of $J$ is in the kernel of restriction, write it as $\sum_\alpha\theta_\alpha s_\alpha$ with $s_\alpha\in L$. It vanishes in $R_2$, so this is a syzygy of the regular sequence $\theta$. Its first syzygies are generated by the Koszul ones, here with scalar coefficients by degree. Hence the formal quadric was zero already, proving injectivity.

To prove surjectivity vary $o$ near any fixed interior origin. For a fixed $i,j$ choose $Z_{ij}(o)\in\operatorname{span}(\ell,z_1,\ldots,z_{r-1})$ representing $z_i*z_j$ and write
$$
 z_i z_j-\ell Z_{ij}(o)=\sum_{\alpha=1}^d\theta_\alpha s_\alpha(o)
 \quad\text{in } R_2,\qquad s_\alpha(o)\in V .
$$
All choices can be made differentiably locally. This is simply a system of linear equations for the coefficients of $Z_{ij}$ and $s_\alpha$: the right hand image has constant dimension by regularity, and the additional $\ell K$ terms are independent modulo that image. Differentiate in $o_\beta$ and pass to $A_2$ at the fixed origin. Since $\partial_\beta\theta_\alpha=-\delta_{\alpha\beta}\ell$, one gets
$$
 \ell\,\partial_\beta Z_{ij}=\ell s_\beta\quad\text{in }A_2 .
$$
Injectivity of $\ell$ on $T$ implies $s_\beta\in L$ since $U_o\subset L$. This holds for all indices in the same expression. The formal difference of the two sides therefore belongs to $J$ and lifts the desired relation, proving (10).

## 4. A finite lift of minimal degree

Extend scalars to $\mathbb C$ for the geometric argument. Set
$$
 Z=\operatorname{Proj} C\subset\mathbb P(L^*)=\mathbb P^{d+r-1},
 \qquad C=\operatorname{Sym} L/(J)
$$
where $(J)$ denotes the ideal generated by the quadrics. The evaluations $q_v=[X_v^*|_L]$ span the ambient space since $L\subset V$. Every edge line $q_v q_w$ is in $Z$, because the quadrics vanish in the face ring. The projection $\pi$ by the $d+1$ base coordinates $p^{(1)},\ldots,p^{(d)},\ell$ takes $q_v$ to $[p_v:1]$.

Write $B_0$ for the polynomial ring in the base coordinates. We claim
$$
 C\simeq B_0\oplus B_0(-1)^{r-1}\quad\text{as a graded module}.       \tag{11}
$$
Modulo the base coordinates, (10) kills every $z_i z_j$, so these products can be reduced to terms of $z$-degree at most one with base coefficients. This yields generation by $1,z_1,\ldots,z_{r-1}$ and shows that $Z$ misses the projection center. To see independence, specialize the base coordinates to $(o,1)$ for any real interior $o$. By (10) the resulting quotient is presented by the multiplication table $z_i z_j=z_i*z_j$ in the unital algebra $K$ of (9), with $\ell=1$. Thus it is isomorphic to that algebra after complexification: it maps onto it and is spanned by the $r$ basis elements. In particular these elements are independent, whether or not the fiber is reduced. The same holds at $(a o,a)$ for any nonzero real $a$, by scaling. Any polynomial relation over $B_0$ between the module generators must therefore have all coefficients vanishing on a real open set, proving (11).

It follows that projection is finite flat and $Z$ is Cohen–Macaulay of pure dimension $d$ and degree $r$. Indeed the base variables are a regular system of parameters by freeness, the Hilbert series is $(1+(r-1)t)/(1-t)^{d+1}$, and every component dominates the base since nonzero base elements are non-zero-divisors.

The components are connected in codimension one. For a general projective line in the base the inverse image has only constant global functions, because its direct image of the structure sheaf on that line is $\mathcal O\oplus\mathcal O(-1)^{r-1}$ by (11) and finite base change. In particular the inverse image is connected. If the components were partitioned into two nonempty groups intersecting only in dimension at most $d-2$, the general line would avoid the projected intersection but its inverse image would meet both groups, a contradiction.

We use the elementary lower bound for an irreducible projective variety: degree is at least one plus codimension in its span (see [Eisenbud–Green–Hulek–Popescu, Theorem 1.4(a)](https://arxiv.org/pdf/math/0404517#page=6)). Order the reduced irreducible components $Z_i$ along a spanning tree of the codimension-one intersection graph, so that each after the first meets a previous one in dimension $d-1$. Write $U_i$ for their vector spans and $d_i$ for their degrees. Then $\dim U_i\le d_i+d$, and each new span meets the previous sum in vector dimension at least $d$. Therefore, writing $h$ for the number of components,
$$
 r+d=\dim\sum_i U_i\ \le\ \sum_i(d_i+d)-d(h-1)
 = d+\sum_i d_i\ \le\ d+r .
$$
Here the first equality uses the spanning points $q_v$ and the last inequality counts degrees without multiplicities. Equality holds throughout. In particular all components have multiplicity one; the Cohen–Macaulay ring has no embedded primes, so $Z$ is reduced. No assertion about reducedness of **every fiber** is needed.

## 5. Stars and separators

We record elementary graph facts. The vertices of $P$ strictly on either given side of a real affine hyperplane induce a connected graph if nonempty: use increasing paths to a unique maximum for a slight generic perturbation of the defining objective. A vertex on the plane has neighbors on both sides if both occur, by the edge criterion for a linear optimum.

Deleting all vertices in a real affine subspace of codimension at least two leaves the graph connected. Choose a hyperplane containing that subspace and avoiding the other vertices. If there are vertices on both sides, the section has dimension $d-1$ and thus has a vertex outside the given subspace. Such a vertex is an interior crossing of an edge, so the two sides are connected. Here we use that a vertex of a hyperplane section must be a vertex of $P$ or an edge crossing, by considering the dimension of the minimal face containing it. Also, for any proper affine subspace, each vertex in it has a neighbor outside it since the incident edge directions span $\mathbb R^d$.

**Irreducible case.** If $Z$ is irreducible, its singular points, if any, form a linear space of dimension at most $d-2$. We include the argument. If projection from a singular point $q$ has image closure of dimension $d$, the latter spans $\mathbb P^{d+r-2}$ and has degree at least $r-1$. A general codimension-$d$ linear space in that target meets the image closure in at least $r-1$ distinct points, all with nonempty finite fibers away from $q$ (use the dense open set of the generically finite projection in characteristic zero). Thus the corresponding codimension-$d$ section of $Z$ through $q$ is finite with at least $r-1$ points besides $q$. At $q$ it has length at least two since the projective tangent dimension before cutting was at least $d+1$. This contradicts total length $r$: the cutting forms, completed by a form nonzero on the finite section, are a homogeneous system of parameters of the Cohen–Macaulay ring.

Hence projection drops dimension. A dense set of points of $Z$ lies on entire lines through $q$ in $Z$, since a general fiber then has dimension one; by closure the same holds for all points other than $q$. Thus $q$ is a cone vertex. Conversely every cone vertex is singular since the tangent space contains the full span and $r>1$. Cone vertices form a linear space: on the affine cone the vectors whose translations by every scalar multiple preserve that cone are closed under linear combinations. Its projective dimension cannot reach $d-1$, since joining such a vertex space to an outside point would give a linear $d$-space in the nonlinear irreducible $Z$.

The projected singular locus is linear of dimension at most $d-2$, since projection is finite and its center misses $Z$. Intersect with the real affine chart and delete all vertices of $P$ there (possibly none). At each remaining vertex $v$ the tangent $d$-plane of $Z$ at $q_v$ contains the lifts of $v$ and all its neighbors, by the edge lines. For each edge $vw$, the two closed stars' vertex sets contain in common all vertices of two distinct facets containing that edge. Those vertices affinely span $\mathbb R^d$ since the facets span distinct hyperplanes. Hence their lifts span at least a projective $d$-plane. For adjacent remaining vertices their tangent $d$-planes must therefore agree. By connectivity all are a single $d$-plane. It contains the lift of every deleted vertex too, by its neighbor outside the deleted subspace. This contradicts spanning.

**Reducible case.** If $h>1$, the last vector span $U_h$ and the sum $W$ of the earlier ones are both proper and meet in vector dimension $d$ by equality in §4. Their projective intersection $D_0$ is a $(d-1)$-plane contained in $Z$: it contains the closed $(d-1)$-dimensional intersection of the last component with earlier ones. It therefore projects isomorphically to a projective hyperplane.

Off its projected hyperplane, each vertex lift lies exclusively in one of the two spans. No edge can connect exclusive vertices of different spans since the edge line is irreducible and contained in their union. If deleting the vertices on the projected hyperplane leaves a connected graph, all remaining lifts would lie in a single span, and so would all deleted lifts by their outside neighbors. This contradicts spanning. By the graph facts, the hyperplane therefore cuts the real chart in a real hyperplane $H_0$ with vertices strictly on both sides.

Let $h_0$ be a real affine functional defining $H_0$. On each strict side all lifts lie in a single span. These spans must be different, again by spanning and the outside-neighbor property. Every vertex on $H_0$ has neighbors on both sides, so its lift belongs to $D_0$. There is no crossing edge between the strict sides. Furthermore the height
$$
 x_v=\max\{h_0(p_v),0\}                                      \tag{12}
$$
belongs to $L$. Indeed on the span of the positive side take the homogeneous pullback of $h_0$ by the base projection and on the other span take zero. These linear forms agree on the intersection, so define a linear form on the entire ambient vector space, evaluated on the lifts normalized by $\ell=1$. This gives $x\in L_{\mathbb C}$ and the evaluations are real, so $x\in L$.

## 6. An invisible crease is impossible

Put $P'=P\cap H_0$, a polytope of dimension $2s-1$. Its boundary $\Lambda$ is precisely the induced subcomplex of $\Delta$ on the vertices in $H_0$. Indeed the hyperplane meets the interior of $P$, and no simplex of $\Delta$ has vertices on both strict sides since there is no crossing edge. Its intersection with each simplex is therefore the face spanned by the vertices on $H_0$. Conversely faces there are faces of the section. In particular $P'$ is simplicial and its missing faces have dimension at most $s$.

Choose now $o\in H_0\cap\operatorname{int}P$. In $A$ the positive height $x=\sum_v x_v X_v$ is equal to the negative height $\sum_v\max\{-h_0(p_v),0\}X_v$, since the difference is in $U_o$. Therefore $x X_v=0$ for every vertex off the section, using the opposite expression and the absence of crossing edges. For the ideal $I$ of $A$ generated by all off-section variables,
$$
 A'=A/I=\mathbb R[\Lambda]/(\text{angular parameters of }P'\text{ at }o).
$$
In particular $A'$ is Gorenstein of socle degree $2s-1$. Multiplication by $x$ gives an injection $A'\to A$ shifting degree by one. It is well-defined by $x I=0$, and nonzero on the socle: a facet of $\Lambda$ is a ridge of $\Delta$ incident with one facet on each side. Indeed it has two incident facets and the section ridge lies between the two sides (alternatively, two on one side would allow the height expression from the opposite side to give zero while the other gives the sum of two positive facet degrees). Thus its monomial times $x$ is a positive multiple of one facet monomial of $\Delta$. A nonzero kernel ideal would meet the socle by perfect pairing. Also $\dim\operatorname{ann}_A I=\dim A'$ by perfect pairing in $A$, since the annihilator of an ideal equals its orthogonal complement. Hence
$$
 \operatorname{ann}_A I=x A.
$$

Since $x\in L$, for $a\in E$ write $x a=\ell b$ with $b\in E$ by (2). Then $\ell X_v b=0$ for every vertex off the section. By (4) this implies $X_v b=0$ for each such vertex. Thus $b=x c$ for some $c\in A_{s-2}$. Injectivity of the shifted map from $A'$ now gives
$$
 A'_{s-1}=\ell A'_{s-2}.
$$
Hard Lefschetz for the section makes this multiplication injective as well, so $h_{s-1}(P')=h_{s-2}(P')$.

This contradicts the generalized lower bound theorem. Indeed [Murai–Nevo, Theorem 1.2](https://arxiv.org/pdf/1203.1720#page=2) with dimension $2s-1$ and index $s-1$ gives a triangulation of $P'$ with no interior face of dimension at most $s$. An inclusion-minimal interior face of the triangulation is then a missing face of $\Lambda$ of dimension at least $s+1$, impossible.

Thus the reducible case too is excluded, proving $r=1$ and (1).
