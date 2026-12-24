# When does the filled join equal the whole polar product?

Research draft.

Let $K=-K\subset\mathbb R^n$ be a convex body and use the notation of [Kuperberg, *From the Mahler conjecture to Gauss linking integrals*, §1](https://arxiv.org/pdf/math/0610904#page=1):
$$
K^\pm=\{(x,y)\in K\times K^\circ:x\cdot y=\pm1\},\qquad
K^\diamond=\{\lambda u+\mu v:u\in K^+,\ v\in K^-,\
\lambda,\mu\ge0,\ \lambda+\mu\le1\}.
$$
The object is the **filled join**, not the convex hull of the two necks. A Hanner polytope here includes any linear image of a body obtained from intervals by iterated Cartesian products and free sums.

**Theorem.** In every dimension,
$$
K^\diamond=K\times K^\circ
\quad\Longleftrightarrow\quad
K\text{ is a Hanner polytope}.
$$
Moreover, among centrally symmetric polytopes, $K^\diamond$ is convex if and only if $K$ is Hanner.

The first assertion gives the converse conjectured in [Kuperberg, §5.1, p. 9](https://arxiv.org/pdf/math/0610904#page=9); the forward construction for Hanner polytopes is noted there. The second assertion concerns polytopes specifically, since ellipsoids also have convex filled joins. The argument connects the radial boundary of a possibly nonsmooth filled join to the classical Hanner–Hansen–Lima facial characterization. It does not use a Mahler volume extremum.

## 1. Radial scales

Write $\|\cdot\|$ for the gauge of $K$, $\|\cdot\|_*$ for its dual, and $\phi(x)=\|x\|^2/2$. For any pair $(p,q)$ minimize the coercive convex function
$$
\phi(X)+\phi(p-X)-q\cdot X.
\tag{1}
$$
If $X$ is a minimizer, there exist $a\in\partial\phi(X)$ and $b\in\partial\phi(p-X)$ with $a-b=q$ by the subgradient sum rule. Here
$$
a\in\partial\phi(X)
\quad\Longleftrightarrow\quad
\|a\|_*=\|X\|,\qquad a\cdot X=\|X\|^2,
$$
by Fenchel equality for $\phi^*(a)=\|a\|_*^2/2$. Hence
$$
(p,q)=(X,a)+(p-X,-b)=\lambda u+\mu v,
\qquad u\in K^+,\quad v\in K^-,
$$
where $\lambda=\|X\|$ and $\mu=\|p-X\|$; a zero summand may be assigned any contact. Conversely every such decomposition with nonnegative scales, without a bound on their sum, gives a minimizer by the same optimality condition.

**The two scales are unique even when the decomposition is not.** If $X$ and $X'$ both minimize (1), the midpoint convexity inequalities for both squared norms must be equalities. By the triangle inequality and strict convexity of the scalar square on $[0,\infty)$ this forces
$\|X\|=\|X'\|$ and $\|p-X\|=\|p-X'\|$.

It follows that the sum of the scales is homogeneous, is positive away from zero, and has $K^\diamond$ as its unit sublevel set. Every pair of contacts with scales summing to one thus gives a point of the radial boundary, in particular a topological boundary point. Every nonzero ray meets this outer join.

## 2. Passing from contacts to disjoint faces

We recall the classical criterion. In a finite-dimensional real normed space with unit ball $K$, let $\operatorname{face}(x)$ denote the minimal face containing $x$. Then $K$ is Hanner if and only if
$$
x,z\in\partial K,\qquad
\operatorname{face}(x)\cap\operatorname{face}(z)=\varnothing
\quad\Longrightarrow\quad
\|x-z\|=2.
\tag{2}
$$
Precisely, [Hansen and Lima, *Acta Math.* 146 (1981), Theorem 3.6(1),(2) and Example 3.8](https://projecteuclid.org/journals/acta-mathematica/volume-146/issue-none/The-structure-of-finite-dimensional-Banach-spaces-with-the-32/10.1007/BF02392457.pdf#page=6) identify (2) with the 3.2 intersection property and record its preservation by $\ell_1$ and $\ell_\infty$ sums. Their Corollary 7.4 gives the converse construction from real lines. These are exactly the two operations in the definition of Hanner polytopes.

Suppose first $K^\diamond=K\times K^\circ$. For every extreme point $x$ of $K$ and extreme point $a$ of $K^\circ$, the pair $(x,a)$ is extreme in the product. Its representation as a convex combination of two contacts and zero therefore forces $|a\cdot x|=1$. Choosing $n$ linearly independent extreme points of $K^\circ$ gives at most $2^n$ possible extreme points of $K$. Thus $K$ is a polytope; in particular each of its faces is exposed.

For $x,z$ as in (2), choose $a,b\in\partial K^\circ$ exposing the respective minimal faces. Then $\|(a+b)/2\|_*<1$, since equality would give a common maximizer in both faces. By §1,
$$
\tfrac12(x,a)+\tfrac12(-z,b)
 =\big((x-z)/2,(a+b)/2\big)
$$
is on the boundary of the filled join, hence of the product. Its first component must be on $\partial K$. This proves (2).

Conversely assume (2). For any contacts $(x,a),(-z,b)$ as displayed and any $t\in[0,1]$, consider
$$
\big(tx-(1-t)z,\ ta+(1-t)b\big).
$$
If the two minimal primal faces intersect, their common point pairs to 1 with $a$ and $b$, so the second component lies on the polar boundary. If they are disjoint, (2) gives a common norming functional for $x$ and $-z$, so the first component lies on the primal boundary. Thus every outer-join point lies on the product boundary. By the radial description in §1 this gives equality of the bodies.

## 3. Convexity for polytopes

Suppose $K$ is a polytope and $K^\diamond$ is convex. We may assume $n\ge2$. Fix a facet $F$ of $K$ and an edge $E$ not parallel to its affine hull. Take relative interior points $x,z$ of $F,E$ respectively, and $a,b$ exposing $F,E$. The midpoint used in §2 is on the boundary, so there is a nonzero supporting covector $(c,d)$ there. Both $(x,a)$ and $(-z,b)$ maximize it. Varying $x$ inside the facet and $z$ along the edge shows that $c$ annihilates both direction spaces. Together they span $\mathbb R^n$, so $c=0$.

Consequently $a,b$ lie on a common supporting hyperplane of $K^\circ$ (the polar projection of the join contains $\partial K^\circ$). This means $F\cap E\ne\varnothing$. Applying the argument to $-E$ also gives $(-F)\cap E\ne\varnothing$. Since $E$ is not parallel to $F$, its endpoints therefore lie on the two opposite facets. Every vertex has at least one incident edge not parallel to $F$, because the incident edge directions span the ambient space. Hence all vertices belong to $F\cup(-F)$, for every facet $F$.

It follows that every vertex pair of $K\times K^\circ$ belongs to one of the two contact sets. Convexity now gives $K^\diamond=K\times K^\circ$, so §2 applies. The converse follows at once from equality with the product.
