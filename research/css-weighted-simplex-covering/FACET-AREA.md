# Covering radius from the ordinary lattice areas of the facets

*Research draft, 13 December 2026. Proposed proof, pending independent review.*

**Theorem.** For any full-dimensional lattice polytope $P$ in
$\mathbb R^d$, $d\ge1$, write

$$
V=d!\operatorname{vol}_d(P),\qquad
A=\sum_{F\ \mathrm{facet}} A_F,\qquad
A_F=\frac{(d-1)!\operatorname{vol}_{d-1}(F)}
{\operatorname{covol}(\mathbb Z^d\cap\operatorname{lin}(F-F))}.
$$

Zero-dimensional normalized volume is one. Then the covering radius
$\mu(P)=\inf\{t\ge0:tP+\mathbb Z^d=\mathbb R^d\}$ satisfies

$$
\boxed{\displaystyle
\mu(P)\le B(P):=\frac{d-1}{2}+\frac{A}{2V}.}                 \tag{1}
$$

There is no non-hollowness hypothesis. We also obtain a finite
equality test and a case of the covering-radius conjecture for
collinear interior points.

The key is to retain the signs of the fractional parts in a simplex
estimate until **after** summing over a triangulation.

## 1. Signed simplex averages

For each facet $F$ let

$$
L_F(x,t)=\langle u_F,x\rangle+b_F t
$$

be its homogenized inward height, so $u_F$ is a primitive integral
inward normal, $b_F\in\mathbb Z$, and $L_F(v,1)\ge0$ on $P$ with
equality on $F$. Put $\rho(s)=2\{s\}-1$ using fractional parts in
$[0,1)$, in particular $\rho(0)=-1$.

First let $R$ be a full-dimensional lattice simplex with vertices
$v_0,\ldots,v_d$. For its facet $F_i$ opposite $v_i$ put
$q_i=L_{F_i}(v_i,1)>0$. The usual lattice pyramid identity gives

$$
V_R=q_i A_{F_i}.                                               \tag{2}
$$

Indeed a lattice basis in the kernel of $u_{F_i}$ extends by a vector
of $u_{F_i}$-value one to an ambient lattice basis, and the determinant
then factors as asserted.

Suppose $t\ge0$ and $x\notin tR+\mathbb Z^d$. Solve
$\sum_i c_i(v_i,1)=(x,t)$. With $\mathbb T=\mathbb R/\mathbb Z$,
consider the finite group

$$
G_R=\left\{g\in\mathbb T^{d+1}:
\sum_i g_i(v_i,1)=0\ \text{in }\mathbb T^{d+1}\right\}.
$$

It is finite because the homogenized vertices are independent.
Coordinate $i$ has image exactly
$(1/q_i)\mathbb Z/\mathbb Z$: the $i$th coefficient of an integral
right-hand side $z\in\mathbb Z^{d+1}$ in this basis is
$L_{F_i}(z)/q_i$, and the numerator runs through all integers by
primitivity. The reductions of all these coefficient vectors modulo
one are precisely $G_R$.

For every $g\in G_R$, the sum of the coefficients $\{c_i+g_i\}$ is
congruent to $t$ modulo one. If it were at most $t$, adding an
appropriate nonnegative integer to one coefficient would give
coverage of $x$ at scale $t$. It is therefore at least $t+1$.
For uniform $g$,

$$
\mathbb E\{c_i+g_i\}
 =\frac{q_i-1}{2q_i}+\frac{\{q_i c_i\}}{q_i}
 =\frac12+\frac{\rho(L_{F_i}(x,t))}{2q_i}.
$$

Averaging the lower bound on the sum and using (2) gives

$$
(2t-d+1)V_R\ \le\
\sum_{F\ \mathrm{facet\ of}\ R} A_F\,\rho(L_F(x,t)).          \tag{3}
$$

## 2. Cancellation over the triangulation

Choose a triangulation of $P$ with lattice vertices. If
$x\notin tP+\mathbb Z^d$, (3) holds for every maximal simplex.
Each internal codimension-one face occurs twice with the same
intrinsic lattice and opposite primitive inward heights $L,-L$.
Its two factors have sum

$$
\rho(s)+\rho(-s)=
\begin{cases}
0,&s\notin\mathbb Z,\\
-2,&s\in\mathbb Z .
\end{cases}
$$

Thus these terms can be discarded in an **upper** bound for the
right-hand side, including at the integer phases. The boundary
simplices subdividing a facet have the same height as that facet,
and their normalized areas add in its fixed lattice. Volumes add
as well. We obtain the signed estimate

$$
(2t-d+1)V\le\sum_{F\ \mathrm{facet\ of}\ P}
                       A_F\,\rho(L_F(x,t))\le A.                \tag{4}
$$

For every $0\le t<\mu(P)$ there is such an uncovered target. Taking
the supremum gives (1).

## 3. Equality and interior lattice points

Write $B=B(P)$. Equality in (1) holds if and only if there is an
$x\in\mathbb R^d/\mathbb Z^d$ such that

$$
L_F(x,B)\in\mathbb Z\quad\text{for every facet }F,
\qquad x\notin\operatorname{int}(BP)+\mathbb Z^d.               \tag{5}
$$

Indeed, in case of equality, take $t_j\uparrow B$ with uncovered
targets $x_j$ in a fixed bounded fundamental region, and pass to a
convergent subsequence. Every $\rho(L_F(x_j,t_j))$ tends to one
by (4), proving integrality in the limit. Interior coverage of that
limit would persist for all sufficiently large $j$. Conversely, if
$\mu(P)<B$, choose $0<a<B$ with $aP+\mathbb Z^d=\mathbb R^d$.
Adding a fixed interior point of $(B-a)P$ gives interior coverage
at scale $B$, impossible under (5).

This is a finite test: $d$ independent facet normals exist by
boundedness, and their congruences in (5) leave finitely many
candidates modulo the lattice since their integer matrix is
nonsingular. For each, the interior condition is a bounded search.

If $p\in\operatorname{int}P\cap\mathbb Z^d$, splitting $P$ into
pyramids at $p$ gives

$$
V=\sum_F A_F L_F(p,1)\ge A.
$$

In particular $\mu(P)\le d/2$, the already known numerical inequality
of [Codenotti–Santos–Schymura, Conjecture A](https://arxiv.org/abs/1903.02866)
(see also [the prior formal proof](https://github.com/lefttosolve2/open-math-agents/pull/128946)).
Moreover **equality forces $P-p$ to be reflexive**: every facet has
lattice distance one from $p$. In that case (5) with $B=d/2$ is
necessary and sufficient; reflexivity alone is not sufficient, as
$[-1,1]^d$ has radius $1/2$ even for $d>1$.

## 4. A collinear case without a simplex assumption

Suppose $P$ has $k\ge2$ distinct collinear interior lattice points
and no facet parallel to their line. Take the extreme two among
these points, $p$ and $q=p+Lu$, with $u$ primitive and $L\ge k-1$.
For each facet the two positive integer heights differ by
$L|\langle u_F,u\rangle|\ge k-1$ in absolute value. Their sum is
at least $k+1$. Adding the two pyramid identities gives

$$
2V=\sum_F A_F(L_F(p,1)+L_F(q,1))\ge(k+1)A.
$$

Hence (1) gives $\mu(P)\le(d-1)/2+1/(k+1)$, the numerical bound in
[Conjecture D](https://arxiv.org/pdf/1903.02866#page=5).
For facets parallel to the line the height difference is zero, so
this argument does not give the general conjecture.

## 5. Three different surface measures

[Hadwiger's inequality, as quoted in Theorem 1.6 of Codenotti, Santos
and Schymura](https://arxiv.org/pdf/1903.02866#page=4), bounds the
covering radius by half the ratio of **Euclidean** surface area to
Euclidean volume, for arbitrary convex bodies. Here both measures
are lattice-normalized and (1) has an additive term. Neither numerical
bound dominates the other: for $[0,L]^d$, $d>1$, integer $L\ge1$,
Hadwiger gives $d/L$ while (1) gives $(d-1)/2+1/L$.

In the same paper, Definition 1.5 and Conjecture C concern simplices
with rational vertex directions about an interior origin. They use
the normalized volumes of the facets **projected along the opposite
vertex direction, in the projected lattice**. Our $A_F$ uses
instead the intrinsic lattice of the facet without projection. For
example, for the triangle with vertices $(-1,-3),(1,0),(0,1)$,
$V=5$ and all three ordinary edge lengths in lattice units are one.
Thus (1) gives $4/5$. The three projected lengths are $4,4,2$
in some order, so the expression in Conjecture C is $1$. Conversely
for twice the triangle with vertices $(-1,-1),(1,0),(0,1)$, (1)
gives $3/4$ whereas the projected expression is $1/2$. Thus (1) is
not the projected-area assertion.
