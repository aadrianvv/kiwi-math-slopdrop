# Every convex body contains a right cylinder of volume at least \(1/(16\sqrt n)\) of its volume

[Z. A. Melzak, *Problems connected with convexity*, Canad. Math. Bull. 8 (1965), 565–573, Problem (38), printed p. 572 / PDF p. 8](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/D8F67E2AFD2A9E1FF5474D2EA1D6DEDD/S0008439500054874a.pdf/problems_connected_with_convexity.pdf#page=8) defines a cylinder as a Euclidean Cartesian product of a segment and an arbitrary \((n-1)\)-dimensional convex body. He gives a universal lower volume fraction of order \(n^{-1}\), and asks for any power \(n^{-a}\) with \(a<1\).

**Theorem.** For every convex body \(K\subset\mathbb R^n\), \(n\ge2\), there is a unit vector \(u\), a convex body \(D\) in an affine hyperplane perpendicular to \(u\), and \(h>0\) such that
\[
 D+[0,h]u\ \subseteq K,\qquad
 \frac{h\,|D|_{n-1}}{|K|_n}\ \ge\ \frac{1}{16\sqrt n}.
\]
In fact one can take \(u\) to be an axis of the covariance ellipsoid of uniform measure on \(K\). The theorem answers the precise exponent-improvement question affirmatively with \(a=1/2\); there is no claim that this exponent or the numerical coefficient is best. The base is not required to be circular, and the cylinder is right, not an affine oblique prism.

## 1. Normalize while preserving the selected right axes

Translate the centroid to zero. In an orthonormal eigenbasis \(e_1,\ldots,e_n\) for the covariance of uniform measure on \(K\), let the positive eigenvalues be \(\sigma_1^2,\ldots,\sigma_n^2\). Apply the diagonal transformation \(T e_j=\sigma_j^{-1}e_j\). Uniform measure on \(L=TK\) now has mean zero and covariance \(I\). Although an arbitrary right cylinder need not remain right upon unwhitening, one parallel to any of the axes \(e_j\) does: \(T^{-1}\) maps \(e_j^\perp\) into itself and \(e_j\) to a positive multiple of itself. The volume fraction is unchanged. It suffices to find a cylinder in \(L\) along one of these very axes.

For this normalization \(L\) contains the Euclidean unit ball. To see it, fix a unit direction \(v\), let \(Y\) be the projection of a uniform point of \(L\) onto \(v\), and let \(b=\sup_{x\in L}x\cdot v\). Then \(W=b-Y\ge0\) has mean \(b\) and variance one. Its survival function \(G(t)=\mathbb P(W\ge t)\), \(t\ge0\), is log-concave by Brunn–Minkowski applied to the superlevel caps (interpolated caps contain the Minkowski interpolation), and \(G(0)=1\). Concavity of \(\log G\) between \(0\) and \(s+t\) gives \(G(s+t)\le G(s)G(t)\), with the zero case immediate. Consequently
\[
 \frac{\mathbb E W^2}{2}
 =\int_0^\infty\int_0^\infty G(s+t)\,ds\,dt
 \le \left(\int_0^\infty G(s)\,ds\right)^2
 = b^2 .
\]
Thus \(1=\operatorname{Var}(W)\le b^2\). This holds for every \(v\), proving the claimed inclusion by the support-function description of convex bodies.

Write \(V=|L|_n\), \(S(L)=\mathcal H^{n-1}(\partial L)\), and \(P_j=|\operatorname{proj}_{e_j^\perp}L|_{n-1}\). Almost everywhere on the boundary the outward unit normal \(\nu\) satisfies \(x\cdot\nu\ge1\) by the unit-ball inclusion. The divergence theorem gives \(S(L)\le nV\). By Cauchy's projection formula and \(\sum_j|\nu\cdot e_j|\le\sqrt n\),
\[
 \sum_{j=1}^n P_j
 =\frac12\int_{\partial L}\sum_j|\nu\cdot e_j|\,d\mathcal H^{n-1}
 \le\frac12\sqrt n\,S(L).
\]
The divergence theorem and projection formula hold for arbitrary convex bodies with interior, for example by the boundary area formula or approximation by polytopes. There is therefore an axis \(u=e_j\) with \(P_j\le \tfrac12\sqrt n\,V\).

## 2. One translated overlap gives a cylinder

Set \(h=1/\sqrt n\) and \(L_h=L\cap(L-hu)\). On each line parallel to \(u\) the chord of \(L\) is an interval, shortened in the overlap by at most \(h\). Integrating over its projected base gives \(V-|L_h|_n\le hP_j\le V/2\).

For a uniform point of \(L\) the coordinate along \(u\) has variance one. Chebyshev’s inequality gives \(|L\cap\{|x\cdot u|>2\}|_n\le V/4\), hence \(|L_h\cap\{|x\cdot u|\le2\}|_n\ge V/4\). Fubini now gives a slice \(D'=L_h\cap\{x\cdot u=t\}\) for some \(t\in[-2,2]\) with \(|D'|_{n-1}\ge V/16\). A positive-area slice is a convex body in its hyperplane. For each \(x\in D'\), both \(x\) and \(x+hu\) lie in \(L\), so their segment lies in \(L\). Thus \(D'+[0,h]u\subset L\), with volume at least \(V/(16\sqrt n)\). Unwhitening yields the claimed right cylinder in \(K\).

The proof uses only classical Brunn–Minkowski, the projection formula and elementary overlap geometry; the new assertion is their combination for the original arbitrary-body right-cylinder question. Searches under Melzak's exact problem number and geometric wording, largest inscribed generalized cylinder/prism, and axial cylinders in isotropic bodies did not locate an exact earlier proof. Melzak’s earlier computation for spheres, right circular-cylinder problems, and decompositions into narrow cylinders concern different scopes. Priority remains provisional.
