# Five coplanar points on a threefold in five-space

**Status** ⬜ Proposed proof, unrefereed. The claim here concerns the dimension-five case of [Ben Green's Problem 73](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf). [S. Sarkar, arXiv:2610.14032](https://arxiv.org/abs/2610.14032), Corollary 1.4, proves the large-dimension assertion for every ambient dimension at least six. His Proposition 1.2 rules out a universal *affinely regular* pentagon in dimension five. Our argument allows the shape of the five points to vary.

**Theorem.** Every nonempty relatively open subset of a $C^3$ embedded three-dimensional submanifold of $\mathbb R^5$ contains five distinct points in an affine two-plane.

A chart reduces the problem to the graph of two real $C^3$ functions $F,G$ on an open set in $\mathbb R^3$. All arguments below allow shrinking this set. We may make invertible linear changes of the two output coordinates. The same conclusion for $C^3$ submanifolds of codimension two in any higher dimension follows by restricting the input to an affine three-space.

Write $A=D^2F$ and $B=D^2G$. We first explain the local mechanism that applies to a generic pencil of Hessians and also to certain degenerate pencils.

## 1. An odd root with an indefinite form

Suppose at one point, translated to the origin, $B(0)$ is invertible and

$$
C(t)=A(0)-tB(0)
$$

has rank two with one positive and one negative eigenvalue at an odd-multiplicity root $t_0$ of $\det C(t)$. We will find the five points arbitrarily close to the origin.

Choose a basis $e_1,e_2,e_3$ in which the quadratic form of $C(t_0)$ is $2x_2x_3$. Parametrize planes near $E_0=\langle e_1,e_2\rangle$ by

$$
L_{a,b}(u,v)=u e_1+v e_2+(au+bv)e_3.
$$

For $H=F,G$ use the rescaling

$$
H_r(x)=2r^{-2}\big(H(rx)-H(0)-r\,dH(0)x\big),\qquad
H_0(x)=D^2H(0)[x,x].
$$

These functions are jointly $C^1$ in $(r,x)$ near each $(0,x)$ by the integral remainder formula. For $r\ne0$ this rescaling is an invertible affine change of the ambient graph coordinates.

The binary quadratic form $q=G_0\circ L_{0,0}$ is nonzero. Otherwise $E_0$ would be contained in its one-dimensional orthogonal complement for $B(0)$. Choose an affine function $\ell$ on $\mathbb R^2$ for which $q=\ell$ is a nonsingular irreducible real conic with infinitely many real points. In diagonal or split coordinates the models are a circle, $uv=1$, and $u^2=v$. Mark five distinct points on this conic, and a sixth point off it. Evaluation at the six points is an isomorphism from polynomials of total degree at most two to $\mathbb R^6$. Indeed, a quadratic vanishing at the first five is a multiple of the conic equation by Bézout's theorem, and the last point forces the multiple to vanish.

For small $(a,b,r)$ move the first five points $z_i$ in the parameter plane so that

$$
G_r(L_{a,b} z_i)=\ell(z_i),\qquad 1\le i\le5.
$$

This is possible with $C^1$ dependence by the implicit function theorem, moving each point along a fixed line transverse to the conic. Keep the sixth point fixed. Distinctness and invertibility of evaluation persist. Interpolate the six values of $(F_r-tG_r)\circ L_{a,b}$ at these nodes by a polynomial of degree at most two, and write its quadratic part as

$$
P_{11}u^2+2P_{12}uv+P_{22}v^2.
$$

The coefficients are $C^1$ functions of $(a,b,r,t)$. When $r=0$ the interpolation is exact, so $P=L_{a,b}^{T} C(t)L_{a,b}$. In particular, at $(r,t)=(0,t_0)$ we have $P_{12}=a$ and $P_{22}=2b$. Thus we can solve $P_{12}=P_{22}=0$ uniquely near $(a,b)=(0,0)$ as functions of $(r,t)$ near $(0,t_0)$.

With this substitution, at $r=0$ the matrix of $C(t)$ in the basis $e_1+ae_3,e_2+be_3,e_3$ is

$$
\begin{pmatrix}
 P_{11} & 0 & d \\
 0 & 0 & c \\
 d & c & h
\end{pmatrix}
$$

with $c=1$ at $t=t_0$. Its determinant is $-c^2 P_{11}$, and the basis change from $e_1,e_2,e_3$ has determinant one. Hence $P_{11}(0,t)$ changes sign across $t_0$, **even for a triple root**. Fix two nearby endpoints of opposite signs. By continuity the signs persist at the endpoints for small positive $r$. The intermediate value theorem then gives a $t$ with all three quadratic coefficients zero.

At this choice $F_r-tG_r$ agrees with an affine function of $(u,v)$ at all six nodes. At the first five, $G_r$ also agrees with an affine function. Consequently those five graph points lie in a two-plane, as required. The sixth node served only to make quadratic interpolation unique.

## 2. Two elementary reductions

If every Hessian in the pencil is singular at every point, take an open set of constant maximal rank $k<3$ for $D^2G$. Then $G$ is affine on some line segment. For completeness, if $k=0$ this is immediate. Otherwise constant-rank coordinates $x=x(s,z)$ give $\nabla G(x)=p(s)$ for $s\in\mathbb R^k$, with $Dp$ of rank $k$. Locally

$$
G(x(s,z))-p(s)\cdot x(s,z)=c(s)
$$

by differentiation in $z$. Differentiation in $s$ gives $Dp(s)^T x=-\nabla c(s)$. For fixed $s$ the fiber is therefore open in an affine $(3-k)$-plane by equality of dimensions and the inverse function theorem. Over a line segment in this fiber the graph lies in a plane, since the $F$ coordinate is free. This reduction also appears in Sarkar, Lemma 3.4.

Otherwise, if some pencil member is definite somewhere, take it as $B$ and change its sign if necessary so that $B$ is positive definite on an open ball. If no definite member exists anywhere, take an invertible member as $B$ on an open ball. Write $T=AB^{-1}$.

* With $B$ positive definite, $T$ is similar to a symmetric matrix. At any point with three distinct eigenvalues, the middle eigenvalue gives a simple root with an indefinite rank-two form, by diagonalizing the pencil by congruence. Section 1 applies. Otherwise the eigenvalues are repeated throughout the ball. If all three always coincide, $A=tB$ everywhere. In the remaining case shrink around a point with exactly two distinct eigenvalues. The double eigenvalue $t$ is $C^1$ locally, since the simple eigenvalue is $C^1$ by the implicit function theorem and the trace gives the sum. Here $T-tI$ has rank one and nonzero trace.
* If the pencil never contains a definite member, take any real root of odd multiplicity of the cubic $\det(A-tB)$ at a given point. A rank-two form there must be indefinite. Indeed, a semidefinite rank-two form would retain two eigenvalues of the same strict sign nearby, and the determinant sign change would give a definite form on one side. Rank at most one forces multiplicity at least two by multilinearity of the determinant, hence three by oddness. Thus unless Section 1 applies somewhere, the only eigenvalue throughout the ball is $t=\operatorname{tr}(T)/3$, and $T-tI$ has rank at most one and trace zero.

We may now shrink to a ball where $T-tI$ has rank one everywhere if such a point exists. The other possibility is $T=tI$ throughout.

## 3. The rank-one cases

Use $y=\nabla G(x)$ as local coordinates, writing $x=x(y)$ and

$$
H(y)=\nabla F(x(y)),\qquad DH(y)=T(x(y)).
$$

Regard $t$ as a function of $y$. If $DH=tI$, symmetry of second derivatives gives $dt(a)b=dt(b)a$ for all $a,b$, so $t$ is constant. Then $F-tG$ is affine, which suffices by restricting to a line in the input.

Otherwise locally write

$$
DH=tI+w\otimes\alpha
$$

for a nonvanishing vector field $w$ and nonvanishing covector field $\alpha$, both $C^1$. Such a factorization follows by using a nonzero column of the rank-one matrix. Put $K=\ker\alpha$. Symmetry of $D^2H$ gives, for $a,b\in K$,

$$
dt(a)b-dt(b)a\in\langle w\rangle. \tag{1}
$$

Here and below the derivative identity is evaluated at a point using constant extensions of the argument vectors.

**Nonzero trace.** In this case $\alpha(w)\ne0$, so $w\notin K$. Equation (1) gives $dt|_K=0$. If $t$ is constant on a ball, the Hessian of $F-tG$ has constant rank one and Section 2's line-segment argument applies. Otherwise shrink to where $dt\ne0$ and use $s=t$ as a coordinate. The tangent spaces of the local connected level surfaces are $K$. Along each surface the derivative of $H-sy$ vanishes, giving

$$
\nabla F(x)-s\nabla G(x)=p(s),\qquad F(x)-sG(x)-p(s)\cdot x=c(s).
$$

The second identity follows by differentiation along the same surface in the original coordinates. Both right sides are $C^1$, by taking a local section of the $s$ coordinate. Differentiating the second identity in $s$, the terms involving the derivative of $x$ cancel, leaving

$$
-G(x)=p'(s)\cdot x+c'(s).
$$

Thus on a fixed level surface both $G$ and $F$ are affine in $x$. Intersect that surface in $x$-space with a transverse affine plane through one of its points. The resulting local curve lifts into an affine two-plane.

**Zero trace.** Now $\alpha(w)=0$, so $w\in K$. Taking $a=w$ and $b$ independent of $w$ in (1) gives $dt(w)=0$. Next take $z$ with $\alpha(z)=1$. Modulo $\langle w\rangle$, the two sides of $D^2H(w,z)=D^2H(z,w)$ give

$$
dt(w) z+D_w w\equiv0\pmod{\langle w\rangle}.
$$

Consequently $D_w w$ is parallel to $w$. The unit vector field $w/|w|$ has zero derivative along itself, so its local integral curve is a straight line $y(s)=y_0+s v$ with constant unit direction $v$. On this line $t=t_0$ is constant and $H(y(s))=H(y_0)+s t_0 v$.

It is important to control the curve in the **original** coordinates too. Since $A$ and $B$ are symmetric,

$$
A-tB=w\otimes(\alpha B)
$$

is symmetric of rank one. Thus $\alpha B$ is a nonzero scalar multiple of $w^T$, and $\alpha(w)=0$ implies $w^TB^{-1}w=0$. Along the line, $x'(s)=B^{-1}v$, hence $v\cdot x'(s)=0$. The input curve lies in the plane $v\cdot(x-x(0))=0$. Moreover

$$
\frac{d}{ds}G(x(s))=y_0\cdot x'(s),\qquad
\frac{d}{ds}F(x(s))=H(y_0)\cdot x'(s).
$$

Both functions therefore agree with affine functions on that curve. The curve is injective because $x(y)$ is a local inverse. It lifts into a two-plane, completing the proof.

## Scope

The result asks only for distinct points, with no regularity or general-position requirement on their configuration. For the lower-dimensional threshold see the [companion argument in ambient dimension four](../../p13b-dimension-four.md). A [separate bound in higher dimensions](higher-dimensions.md) uses Sarkar’s equivariant zero lemma. The maximum guaranteed number in ambient dimension five remains undetermined here.
