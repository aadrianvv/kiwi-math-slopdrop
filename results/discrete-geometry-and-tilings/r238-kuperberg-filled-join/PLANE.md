# Kuperberg's planar filled join: the maximum and a convexity obstruction

Companion to the [product and convexity theorem](PROOF.md).

Let $K=-K$ be a planar convex body, with polar $K^\circ$. Put
$$
K^\pm=\{(x,y)\in K\times K^\circ:x\cdot y=\pm1\},\qquad
K^\diamond=\{\lambda u+\mu v:u\in K^+,\ v\in K^-,\
\lambda,\mu\ge0,\ \lambda+\mu\le1\}.
$$
We use the **filled join** notation in [G. Kuperberg, *From the Mahler conjecture to Gauss linking integrals*, §1](https://arxiv.org/pdf/math/0610904v3#page=1), not the earlier convention using that symbol for a convex hull.

**Theorem.** In dimension two,
$$
|K^\diamond|_4\le8,
$$
with equality precisely for parallelograms. Also, for every centrally symmetric polygon with at least six sides, $K^\diamond$ is nonconvex. Nonconvex examples exist even for smooth $K$ of strictly positive curvature.

This answers the explicitly mentioned planar maximum case and the general yes/no convexity question in [Kuperberg, §5.1, p. 9](https://arxiv.org/pdf/math/0610904v3#page=9). It does not assert the maximum in dimensions $n\ge3$.

## 1. An exact identity

Write $A=|K|$, $B=|K^\circ|$, $P=AB$. With $n$ denoting outer unit normal and $d\ell$ arclength on $\partial K$, put
$$
M=\int_{\partial K}\frac{nn^\top}{x\cdot n}\,d\ell .
$$
We claim that
$$
3|K^\diamond|_4=P+\det M.
\tag{1}
$$
In particular both terms on the right are invariant under linear changes of coordinates: for $P$ this is immediate and for the join use $(x,y)\mapsto(Tx,T^{-\top}y)$.

First take $K$ smooth with strictly positive curvature. Parametrize $U=(x,y)\in K^+$ by counterclockwise $x\in\partial K$, where $y=n/(x\cdot n)$ runs counterclockwise around the polar. Use separately $V=(x',-y')$ on the negative neck with the corresponding orientation. The Jacobian of the filled-join parametrization, for the variable order $\lambda$, first angle, $\mu$, second angle, is
$$
\lambda\mu\,\det(U,dU,V,dV).
$$
It is positive in the interior: writing $\phi(x)=\|x\|_K^2/2$, the two pairs of columns lie on graphs of $D^2\phi(x)$ and $-D^2\phi(x')$, respectively, over positive planar frames. Both Hessians are positive definite: in the radial and tangent frame the mixed entry vanishes by homogeneity, and the diagonal entries are positive by the gauge normalization and positive curvature. In primal and dual blocks the determinant factors as the two positive frame determinants times $\det(-D^2\phi(x')-D^2\phi(x))$, positive in dimension two. The parametrization is injective there: given $(p,q)$, the first primal summand is the unique minimizer in $X$ of
$$
\phi(X)+\phi(p-X)-q\cdot X.
\tag{2}
$$
Indeed $q=\nabla\phi(\lambda x)-\nabla\phi(\mu x')$ by homogeneity, and strict convexity gives uniqueness. The summands recover both scales and contacts. Thus integrating over the radial simplex gives the factor $1/24$; the boundary parameter strata have four-dimensional measure zero.

Use the two standard coordinate planes, with $J$ rotation through $\pi/2$. In the integrated bivector $\int U\wedge dU$ the pure planar coefficients are $2A,2B$, and the matrix of mixed coefficients is
$$
T=\int(x\,dy^\top-dx\,y^\top)=-2\int dx\,y^\top=-2JM.
$$
For $\int V\wedge dV$ the two pure coefficients are unchanged and $T$ changes sign. Their exterior product has coefficient $8AB+2\det T=8(P+\det M)$, proving (1).

Here are details on passage to general $K$. A Lipschitz parametrization of $K^+$ is obtained by taking $z\in S^1$, minimizing
$\phi(a)+|a-z|^2/2$, setting $b=z-a$, and putting
$$
(x,y)=(a,b)/\sqrt{a\cdot b}.
$$
Indeed $b\in\partial\phi(a)$, so $a\cdot b=\|a\|_K^2=\|b\|_{K^\circ}^2>0$. Conversely one recovers $z=(x+y)/|x+y|$ by homogeneity. Monotonicity of the subgradient makes $a,b$ 1-Lipschitz in $z$. For smooth positive-curvature symmetric approximants tending to $K$ in Hausdorff distance, the minimizers converge uniformly by uniqueness and compactness, hence so do the contact parametrizations, with a uniform Lipschitz bound. Such approximation is available by smoothing the support function by rotations and adding small disks.

The line integrals above converge by uniform convergence and weak convergence of derivatives. The identity $\int dx\,y^\top=JM$ continues to hold: the boundary projection follows the positively oriented boundary once, allowing pauses over corners. More explicitly, it has degree one by $x\cdot z>0$, the fiber over any $x$ is connected because the supporting polar face is connected, and the arclength-null set of nonsmooth boundary points contributes nothing to the arclength integral. Indeed, connected fibers and degree one make the boundary projection monotone in counterclockwise order: between any two angles on a lifted turn it cannot pass a boundary point in reverse order without disconnecting a fiber. Equivalently, cut at a single-point fiber (a smooth point of the boundary) and use the interval version of this observation. The arclength coordinate of the resulting path is absolutely continuous, as its increments are the lengths traversed by a Lipschitz path with only pauses. The usual one-dimensional substitution then gives the stated integral.

The filled joins also converge in volume. Their parametrizations converge uniformly, as do the outer joins given by $\lambda+\mu=1$. The limiting outer join is a Lipschitz image of a three-dimensional parameter set and has four-dimensional measure zero. For each smooth approximant the boundary is contained in the outer join: formula (2) recovers the gauge sum of the two primal summands continuously in $(p,q)$, including a zero summand; the filled join is exactly its sublevel set at 1. See also the radial argument in [the product proof](PROOF.md), which works without smoothness. Thus off the limiting outer join the indicators converge. In fact for a point of the limiting filled join outside the outer join, a ball about it misses all approximating boundaries eventually and contains points of the approximating filled joins. Points outside the limiting filled join are excluded eventually by compactness. This proves volume convergence and (1) without a smoothness assumption.

## 2. Selecting a movable pair

Let the counterclockwise vertices of a symmetric polygon be $v_i$, taken cyclically with no redundant vertices. Suppose there are at least six. For each three consecutive vertices $u,v,w$ write
$$
v=\lambda u+\mu w,\qquad s=\lambda+\mu.
$$
Here $u,w$ are independent, $\lambda,\mu>0$, $s>1$, and $|\lambda-\mu|<1$: the first assertions follow from cyclic order and strict convexity at $v$; if $\lambda\ge1+\mu$, for instance, then $u$ could not be an extreme point in the presence of $v,-w,0$.

There is always a choice with $s\le2$. To see this let $d_i=\det(v_i,v_{i+1})$ and $e_i=\det(v_{i-1},v_{i+1})$. We have
$$
\sum_i e_i\ge\sum_i d_i .
$$
For six vertices this is equality by antipodality. Insert an opposite pair into a smaller symmetric polygon, or read the operation backwards by deleting an opposite pair. The difference $\sum(e_i-d_i)$ is twice the polygon area minus the sum of doubled ear areas, since the doubled ear at $i$ is $d_{i-1}+d_i-e_i$. At one insertion let the old edge vector $b+c$ be replaced by $b,c$, with preceding and following edge vectors $a,d$. The doubled area increases by $\det(b,c)$, while the sum of doubled ears changes by
$\det(b,c)-\det(a,c)-\det(b,d)$.
The increments from the opposite insertion add, since the altered ears have disjoint index neighborhoods. In the new polygon both $\det(a,c)$ and $\det(b,d)$ are positive by cyclic ordering of edge directions and antipodality. This proves the inequality by induction. Since $s_i=(d_{i-1}+d_i)/e_i$, the desired choice follows.

## 3. The competing terms along a slide

Normalize such a pair by $u=(1,0)$ and $w=(0,1)$, and vary $v=(\lambda,\mu)$ and $-v$ keeping $s$ fixed. The original polygon lies in the interior of a bounded interval of strict convexity of this ordered polygon with all edges retained. At each endpoint there are fewer extreme vertices. Indeed the conditions are the strict supporting halfplane inequalities of consecutive edges against remaining vertices, affine along this movement (any moving vertices in the same determinant have parallel velocities); $|\lambda-\mu|<1$ bounds the interval and $s>1$ keeps both coefficients positive even at its ends. The fixed vertices $\pm u,\pm w$ maintain full dimension.

The area $A$ is constant. Deleting the moving pair yields a fixed polygon, with polar area $B_0$. In the polar this slide cuts two corners from the fixed polar, with intercepts $(s-1)/\lambda$ and $(s-1)/\mu$ measured from $(1,1)$ and its opposite in the two axial slack coordinates. Hence
$$
B=B_0-\frac{(s-1)^2}{\lambda\mu}.
$$
For the polygon,
$$
J^\top M J=\sum_i \frac{(v_{i+1}-v_i)(v_{i+1}-v_i)^\top}{d_i}.
$$
Let $N$ be the sum over the edges not incident to the moving pair. The other four terms give
$$
J^\top M J=N+2(2-s)
\begin{pmatrix}1&-1\\-1&1\end{pmatrix}
+2(s-1)^2\begin{pmatrix}1/\mu&0\\0&1/\lambda\end{pmatrix}.
$$
Expanding the determinant, for a parameter $\beta$ the expression $\beta P+\det M$ is a constant plus
$$
\frac{(s-1)^2}{s}
\left(\frac{4+2sN_{11}-\beta A}{\lambda}
+\frac{4+2sN_{22}-\beta A}{\mu}\right).
\tag{3}
$$

We show that the coefficients are positive for $\beta=1$, and uniformly allow a larger $\beta$ when $P$ stays away from 8. Write $R=\max_{x\in K}|x_1|$. Every vertical chord has length at most 2, the central chord length, by symmetry and convexity. Thus $4R\ge A$. The total variation in the first coordinate along the boundary equals $4R$. Its part on the removed four edges is $2(|\lambda-1|+\lambda)\le2s$. On the remaining edges it is at least 2 by the two paths from $w$ to $-u$ and from $-w$ to $u$. Their total determinant weight is $2(A-s)$; in particular $A-s\ge1$ by the area of the polygon after deletion. Cauchy–Schwarz gives
$$
N_{11}\ge\frac{\max(2,\,4R-2s)^2}{2(A-s)} .
\tag{4}
$$
The second coordinate satisfies the same estimate with its own half-width.

For a nonparallelogram $4R>A$: equality would mean all vertical chords over the interior of the projection have length 2, forcing the upper and lower graphs to be parallel affine functions. For $P\ge8+\delta$ the inequality improves to $4R\ge(1+\eta)A$ for some $\eta=\eta(\delta)>0$ uniform over these polygons and both directions under consideration. Indeed the ratio is $4\max_{x\in K}|\det(x,w)|/|K|$ with $w\in\partial K$, invariant under simultaneous linear changes of coordinates. Normalize by John's theorem and use compactness, continuity and the equality condition just proved. Parallelograms have $P=8$.

Here is the scalar check. For $1\le s\le2$, $A\ge s+1$ one has
$$
4+\frac{s\max(2,A-2s)^2}{A-s}\ge A.
$$
If $A\le2s+2$, the left minus right is decreasing in $A$, and at $2s+2$ it is nonnegative since $4s\ge(2s-2)(s+2)$. Above that threshold multiply the difference by $A-s$. The resulting quadratic
$s(A-2s)^2-(A-4)(A-s)$ has nonnegative second derivative and derivative $s>0$ at the threshold. Equality is possible only at $s=2$, $A=6$, where replacing $A-2s$ by $4R-2s$ makes it strict. With the uniform improvement $4R\ge(1+\eta)A$, the ratio of the improved left side to $A$ exceeds 1 uniformly: this follows by compactness for bounded $A$ and the limiting lower bound $(1+\eta)^2$ for large $A$.

Consequently (3) is strictly convex for $\beta=1$, and also for some $\beta=1+\epsilon(\delta)>1$ whenever the starting polygon satisfies $P\ge8+\delta$. The coefficients in (3) are constant along the entire slide, so no intermediate lower bound on $P$ is required.

## 4. Maximum and equality

For $\beta=1$ the slide strictly increases $P+\det M$ at one of its endpoints. Iterating reaches a parallelogram. For the square $[-1,1]^2$ we have $P=8$ and $M=4I$, hence the upper bound is 24. By (1) and continuity this gives $|K^\diamond|_4\le8$ for all symmetric planar convex bodies.

If an initial polygon has $P>8+\delta$, instead use $\beta=1+\epsilon(\delta)$, stopping as soon as the product is at most $8+\delta$. This happens in finitely many steps since the vertex count decreases. The first bound at the terminal polygon gives
$$
P+\det M\le24-\epsilon(\delta)(P-8-\delta).
$$
This estimate passes to every body with $P>8+\delta$ by symmetric polygonal approximation. By the [planar symmetric Mahler inequality with its equality case](https://arxiv.org/pdf/1507.01481#page=41), every nonparallelogram has $P>8$. Taking a suitable $\delta>0$ proves the equality assertion.

## 5. Failure of convexity

Take adjacent edges of a centrally symmetric polygon with at least six sides. Write $a,b$ for their polar vertices and choose $x,z$ in the respective relative interiors. The midpoint
$$
(p,q)=\tfrac12(x,a)+\tfrac12(z,-b)
$$
is a boundary point of $K^\diamond$. Indeed in every filled-join decomposition the first primal summand minimizes (2) by subgradient optimality, with the subgradient scaling by the same nonnegative factor as the point. At $X=x/2$ this convex objective agrees locally with a quadratic with Hessian $aa^\top+bb^\top>0$, since the gauge is locally linear in the two relevant edge cones. Thus its minimizer is unique. The primal summands are necessarily $x/2,z/2$, so the scales must sum to 1. Scaling $(p,q)$ radially outward would require a sum larger than 1, by homogeneity and uniqueness.

If the filled join were convex, a supporting covector there would be maximal on both $(x,a)$ and $(z,-b)$. Varying the primal points in their two nonparallel edges forces the primal component of this covector to be zero. The dual component would then support $K^\circ$ simultaneously at $a$ and $-b$, impossible since these are nonadjacent vertices. This proves nonconvexity. Finally the uniform contact approximation of §1 gives Hausdorff convergence of filled joins. Since convexity is closed under this convergence, the failure persists for sufficiently close smooth symmetric approximants of positive curvature.
