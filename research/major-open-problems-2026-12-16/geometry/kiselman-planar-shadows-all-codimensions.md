# Planar shadows of convex bodies: Kiselman's regularity in every codimension

**Theorem.** Let \(K\subset\mathbb R^n\) be a compact convex body with nonempty interior and \(C^{2,1}\) boundary (two continuous derivatives, locally Lipschitz Hessian in boundary charts). The image of \(K\) under every linear surjection to \(\mathbb R^2\) has an everywhere twice differentiable boundary. This means differentiability of the derivative of a local boundary graph at every point; the second derivative need not be continuous. If \(K\) is definable in an o-minimal expansion of the real field, the planar shadow is \(C^2\). If \(\partial K\) is real analytic, it is \(C^{2,\alpha}\) for some \(\alpha>0\) depending on the body and projection.

More generally, at a point of any higher-dimensional shadow, the second-order expansion is the lower envelope of explicit quadratic forms indexed by the supporting fiber of the original body. In particular, a singleton supporting fiber guarantees twice differentiability at that point. Strictly convex \(C^{2,1}\) bodies therefore have everywhere twice differentiable shadows in every target dimension, without an assertion of continuity of their Hessians.

**Sources and scope.** Kiselman, [*How smooth is the shadow of a smooth convex body?*](https://doi.org/10.1112/jlms/s2-33.1.101), J. London Math. Soc. 33 (1986), 101–109, and [the author's parallel Serdica text, 12 (1986), 189–195, §1](https://www.math.bas.bg/serdica/1986/1986-189-195.pdf#page=2), prove exactly the above planar regularity for \(n=3\) and point out that questions remain for general projections. [Sedykh, 1989, pp. 86–87 in the original](https://www.mathnet.ru/eng/faa1059), gives the obstruction for higher-dimensional target hyperplanes, with a segment in the supporting fiber and direction-dependent minima of its curvature forms. Our lower-envelope formula credits this insight and applies also to arbitrary-size supporting fibers and arbitrary codimension, with a genuine Fréchet second derivative for every planar target. The loss of \(C^2\) for higher-dimensional targets even with analytic strictly convex input is consistent with [Bogaevsky's example as discussed by Indrei–Nurbekyan, §1.2](https://arxiv.org/pdf/1311.5865#page=3). Targeted searches for Kiselman's planar theorem in higher codimension and Schur-complement formulas with arbitrary supporting fibers did not find this result. The proof does not assert \(C^2\) for higher-dimensional shadows.

## 1. Reduction at a fixed support point

Choose complementary linear coordinates so that the projection forgets some variables. At a chosen boundary point of the shadow, translate to the origin and take a supporting hyperplane horizontal. Its lifted supporting hyperplane for \(K\) is horizontal also (in particular it contains the forgotten directions). Let \(x\in\mathbb R^k\) be retained horizontal coordinates, \(y\in\mathbb R^m\) forgotten coordinates, and keep the height \(w\). The supporting fiber in \(K\) above the center of the shadow chart is a nonempty compact set of points \((0,y_0,0)\) in this plane. Every such point has this tangent hyperplane by \(C^1\) smoothness.

The lower boundary of \(K\) near a fiber point is a convex \(C^{2,1}\) function \(F_{y_0}(x,\hat y)\), with \(\hat y=y-y_0\), zero value and gradient at its origin. The shadow bottom height \(h(x)\) exists, satisfies \(0\le h(x)\le F_{y_0}(x,0)\), and is a local boundary graph; one input chart with \(y=y_0\) fixed already gives a strictly positive upper vertical interval in the section near zero. It is convex. If \((x_j,y_j,h(x_j))\) are minimizing points with \(x_j\to0\), any cluster point by compactness belongs to the supporting fiber. Near that cluster point the minimizing points lie on the local lower graph (an interior point or any point above that graph could be lowered).

The function \(h\) is locally \(C^{1,1}\): choose a finite collection of such charts covering the compact fiber, each with a smaller precompact interior subchart still covering in union. All sufficiently nearby minimizing points belong to their union, and shifting their \(x\) coordinates a short common amount stays in their original charts. Holding their forgotten coordinate fixed gives the upper second-difference bound by the uniform Hessian bounds of these charts; the lower bound is convexity. Mollifying shows local Lipschitzness of the gradient.

Fix now one supporting fiber point and a chart \(F=F_{y_0}\). Write the Hessian at zero in retained and forgotten blocks \(A,B,C\), so \(C=F_{\hat y\hat y}\) and \(B=F_{x\hat y}\). Split \(\hat y=(u,v)\) into the positive eigenspace and kernel of \(C\). The positive \(u\)-block is invertible, so for small \(x,v\) the equation \(F_u=0\) gives a unique interior \(u=U(x,v)\) by the implicit function theorem. If that block is empty omit this elimination. The reduced \(g(x,v)=F(x,U(x,v),v)\) is convex on a smaller box: it is the minimum over a fixed small convex \(u\)-box for all these \(x,v\). It is \(C^{2,1}\) by the exact Schur Hessian formula \(D^2g=F_{(x,v)(x,v)}-F_{(x,v)u}F_{uu}^{-1}F_{u(x,v)}\) at \(u=U(x,v)\): the \(C^1\) implicit map is locally Lipschitz and the indicated second derivatives and inverse matrix are Lipschitz there. The PSD Hessian of \(F\) annihilates the full vector \((0,0,v)\) for each \(v\) in the kernel block, since the corresponding quadratic form vanishes. Thus
\[
  g_{vv}(0,0)=g_{xv}(0,0)=0,\qquad g_{xx}(0,0)=H(y_0):=A-BC^+B^\mathsf{T},
\]
with \(C^+\) the inverse on its range and zero on its kernel. Here \(0\le H(y_0)\le A\).

## 2. The degenerate mixed term and the exact expansion

Set \(q(v)=g_x(0,v)\). Convexity in \(v\) gives
\[
0\le g(x,v)-g(x,0)-g_v(x,0)\cdot v
  \le g(0,v)+q(v)\cdot x+\delta(v)|x|^2                    \tag{1}
\]
for all \(x\) in a fixed sufficiently small ball, with \(\delta(v)\ge0\) tending to zero as \(v\to0\). Indeed, the Taylor remainder in \(x\) of \(g(x,v)-g(x,0)\) is bounded by \(|x|^2\) times the uniform modulus of continuity of \(g_{xx}\) in \(v\). Also \(g_v(0,0)=0\), \(g_{vx}(0,0)=0\), and Lipschitzness of the Hessian gives \(g_v(x,0)=O(|x|^2)\), so subtracting its inner product with \(v\) adds \(O(|v||x|^2)\).

Let \(\rho>0\) be a radius of such an \(x\)-ball and \(\lambda(v)=\delta(v)+|q(v)|/\rho\). In (1) take \(x=-q(v)/(2\lambda(v))\) whenever \(q(v)\ne0\); the norm of this test point is at most \(\rho/2\). One obtains
\[
 |q(v)|^2\le4\lambda(v)g(0,v),\qquad \lambda(v)\longrightarrow0.       \tag{2}
\]
This includes \(q=0\) directly, and does not assume any finite order of vanishing of \(g(0,v)\). In the separate Taylor expansion of \(g(x,v)\), its second \(x\)-derivative tends to \(H(y_0)\) as \((x,v)\to0\). By (2) and completing the square in \(\sqrt{g(0,v)}\),
\[
 g(x,v)\ge \tfrac12 x^\mathsf{T}H(y_0)x+o(|x|^2)\quad
 \text{as }(x,v)\to0.                                        \tag{3}
\]
The error in (3) is uniform as the pair tends to zero, since the possible lower loss from \(g(0,v)+q(v)\cdot x\) is at most \(\lambda(v)|x|^2\). Conversely the feasible chart point \(v=0,\ u=U(x,0)\) gives
\(h(x)\le g(x,0)=\tfrac12 x^\mathsf{T} H(y_0)x+o(|x|^2)\) for each fixed \(y_0\).

For completeness the cluster-point argument proves the full expansion
\[
 h(x)=\tfrac12 Q(x)+o(|x|^2),\qquad
 Q(x)=\inf_{y_0\ \text{in the supporting fiber}} x^\mathsf{T}H(y_0)x.    \tag{4}
\]
The matrices \(H(y_0)\) are uniformly bounded, by \(H(y_0)\le A\) and the finite boundary chart cover, so \(Q\) restricted to the unit sphere is Lipschitz, whether or not the minimizing form varies continuously in the fiber. On any sequence \(x_j=r_j e_j\to0\), take a subsequence where \(e_j\to e\) and an actual minimizing point converges to \(y_0\) in the supporting fiber. Those points are interior in the local chart and satisfy \(F_u=0\), so (3) gives the lower limit \(2h(x_j)/r_j^2\ge Q(e)+o(1)\). For the upper limit use the chart test at any fixed fiber point and then take the infimum of its form evaluated at \(e\). Lipschitz continuity of \(Q\) on unit vectors and compactness of the direction sphere give (4) along all sequences.

## 3. Fréchet curvature and tame continuity

A convex \(C^1\) function with a second-order expansion by a quadratic form at its center has a differentiable gradient there. In fact, if \(|h(x)-\tfrac12 x^\mathsf{T}Hx|\le\epsilon(r)|x|^2\) on a ball of radius \(r\) with \(\epsilon(r)\to0\), bound each directional component of the gradient at \(x\ne0\) between its two secant slopes at distance \(s=\eta|x|\), for any fixed \(0<\eta<1\). The quadratic errors in the slopes are \(O(s)\); the other errors are \(O(\epsilon(2|x|)|x|/\eta)\), uniformly in unit direction. Taking first \(x\to0\) then \(\eta\downarrow0\) gives \(\nabla h(x)-Hx=o(|x|)\). Conversely, a differentiable gradient gives the usual quadratic expansion. In (4) this proves an exact criterion: a second derivative exists if and only if \(Q\) is a quadratic form. For \(k=1\) the lower envelope is always \(x^2\inf H(y_0)\); for a singleton fiber it is always that one form in any dimension. This explains the two principal differentiability statements.

Finally, in a planar shadow the \(C^{1,1}\) local bottom graph is definable when the body is definable. Its everywhere existing second derivative is definable as a limit and locally bounded. By one-variable definable monotonicity it has finite one-sided limits at each point. The mean value theorem on the first derivative makes both limits equal to its derivative at the point, already known to exist by (4). Hence the second derivative is continuous. For a compact real-analytic body, a finite cover by precompact analytic boundary charts gives globally subanalytic boundary and body (use the convex hull of the boundary and Carathéodory's theorem for the latter). The projection and all local graph derivatives are then globally subanalytic. The compact Łojasiewicz inequality, or one-variable power boundedness applied to the inverse of the definable modulus of continuity, gives a Hölder exponent on each compact subchart; take a finite cover. No lower bound uniform in the pair is asserted.