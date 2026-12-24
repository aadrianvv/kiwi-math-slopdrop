# A sharp Gaussian affine-surface-area maximizer

Research manuscript. Independently checked internally; not externally refereed.

## 1. Result and sources

Let \(d\ge2\), let \(\kappa_d\) be the volume of the unit Euclidean \(d\)-ball \(B\), and put \(a=(d-1)/(d+1)\). Among all convex bodies in \(\mathbb R^d\), with no size, symmetry, or centering constraint, the functional
\[
 \int_{\partial K} e^{-|x|^2/2}\,\kappa_K(x)^{1/(d+1)}\,d\mathcal H^{d-1}(x)
\]
is maximized uniquely by \(R B\) centered at the origin, where \(R^2=da=d(d-1)/(d+1)\). Its maximum is \(d\kappa_d (da/e)^{da/2}\). The curvature here is the usual generalized Gaussian curvature of a convex boundary, defined at almost every boundary point. Hence the theorem includes nonsmooth convex bodies. Werner's printed normalization \((2\pi)^{-d}\), or the usual Gaussian probability normalization \((2\pi)^{-d/2}\), simply multiplies this value.

This answers the literal [Werner Problem 7 of the December 2019 Workshop in Convexity and Geometric Aspects of Harmonic Analysis, p. 2](https://glivshyts6.math.gatech.edu/Problem%20list.pdf#page=2). It is a weighted classical affine surface area, not ordinary Gaussian perimeter, fixed Gaussian-volume isoperimetry, the mean-curvature-weighted problem, or c-affine surface area for ball bodies. The only geometric inequality used below is the classical affine isoperimetric inequality in its generalized-curvature form (see [Böröczky–Figalli–Ramos, *Isoperimetric inequalities, Brunn–Minkowski theory and Minkowski-type Monge–Ampère equations on the sphere*, Theorem 8.9.10](https://www.renyi.hu/~carlos/Book-Brunn-Minkowski.pdf#page=378)). Exact-phrase and formula searches, and targeted searches of the current open-problem repositories, did not locate this Gaussian maximizer result.

The same proof gives a radial-weight extension: for \(W(r)=\exp(-r^\gamma/\gamma)\) and \(\gamma\ge1+a=2d/(d+1)\), the unique maximizer is \(R B\) with \(R^\gamma=da\), and the maximum is \(d\kappa_d(da/e)^{da/\gamma}\). The Gaussian is \(\gamma=2\). No classification is claimed below the stated exponent range.

## 2. Clipping and a one-variable calibration

Write \(\Omega(K)=\int_{\partial K}\kappa_K^{1/(d+1)}d\mathcal H^{d-1}\) and \(U(r)=|K\cap rB|/\kappa_d\). The latter is absolutely continuous, nondecreasing, satisfies \(0\le U(r)\le r^d\), and is eventually constant. For almost every \(r>0\), the two boundary pieces of \(K\cap rB\) are disjoint up to an \(\mathcal H^{d-1}\)-null set. Indeed the possible overlap is \(\partial K\cap r\partial B\), and distinct \(r\)'s give disjoint sets on a boundary of finite area; hence it has positive area for at most countably many \(r\). Curvature is local away from their seam. The portion on \(r\partial B\) has curvature \(r^{-(d-1)}\) and area \(\kappa_d U'(r)\), by coarea (or polar coordinates). A radius before the intersection has positive volume has zero contributions for almost every such radius. Therefore the classical affine isoperimetric bound for \(K\cap rB\) gives
\[
 \frac{1}{d\kappa_d}
 \int_{\partial K\cap rB}\kappa_K^{1/(d+1)}\,d\mathcal H^{d-1}
 \le U(r)^a-\frac1d r^{-a}U'(r). \tag{1}
\]
There is equality in (1) at almost every radius for \(K=RB\).

Use \(W(r)=\exp(-r^\gamma/\gamma)\), \(g(r)=-W'(r)=r^{\gamma-1}W(r)\). Layer cake and (1), then integration by parts, give the bound for the normalized weighted area
\[
 J(U)=\int_0^\infty \left[g(r)U(r)^a+
                      \frac1d(g(r)r^{-a})'U(r)\right]\,dr. \tag{2}
\]
At zero the boundary term is \(O(r^{d+\gamma-1-a})\) by \(U(r)\le r^d\); at infinity it vanishes by Gaussian or stretched-exponential decay and boundedness of \(U\).

Set \(R=(da)^{1/\gamma}\) and \(U_0(r)=\min(r^d,R^d)\). The integrand of (2) is strictly concave in its nonnegative scalar argument, since \(0<a<1\) and \(g>0\). Its derivative at \(U_0\), denoted \(L(r)\), bounds
\[
 J(U)-J(U_0)\le \int_0^\infty L(r)(U(r)-U_0(r))\,dr.
\]
On \(0<r<R\), this derivative is
\[
 L(r)=\frac{W(r)}d r^{\gamma-2-a}
               [da+\gamma-1-a-r^\gamma]\ge0 .
\]
Here \(U-U_0\le0\). On \(r\ge R\), it is
\[
 L(r)=\frac{W(r)}d r^{\gamma-2-a}
  [R^{\gamma-1-a}r^{1+a}+\gamma-1-a-r^\gamma] .
\]
When \(\gamma>1+a\) the bracket is positive at \(R\), strictly decreasing for \(r\ge R\), and eventually negative, so \(L\) has exactly one sign change, from positive to negative. Also
\[
 \int_R^\infty L(r)\,dr
 = a R^{-(a+1)}W(R)-\frac{R^{\gamma-1-a}}d W(R)=0 .
\]
Since \(U(r)-R^d\) is nondecreasing, subtract its value at the sign-change point in this last integral, leaving nonpositive products everywhere. Thus the tail contribution is nonpositive. When \(\gamma=1+a\) the bracket on the tail is identically zero, giving the same conclusion. All tangent integrals converge, at zero by \(U,U_0\le r^d\).

Consequently \(J(U)\le J(U_0)\), which is exactly the normalized weighted area of \(R B\) by equality in (1). For equality, strict pointwise concavity in (2) forces \(U=U_0\) almost everywhere and hence everywhere by continuity. It follows that \(K\) contains every \(rB\) with \(r<R\), since it is closed and takes their full volume, while its total volume is \(\kappa_dR^d\). A convex body strictly containing \(RB\) has strictly larger volume, so \(K=R B\). Evaluating the area on this ball gives \(d\kappa_d R^{da}W(R)=d\kappa_d(da/e)^{da/\gamma}\), as claimed.
