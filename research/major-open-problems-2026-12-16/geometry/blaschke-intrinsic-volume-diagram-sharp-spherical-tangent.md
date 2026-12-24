# The missing Blaschke boundary has slope six at the ball

**Theorem.** For a convex body \(K\subset\mathbb R^3\), let \(V,S,M\) be its volume, surface area, and integral mean curvature (the coefficients of \(1,t,t^2\) in \(|K+tB|\)). Put
\[
 x(K)=4\pi S/M^2,\qquad y(K)=48\pi^2 V/M^3,
 \qquad Y_-(x)=\min_{K:\,x(K)=x}y(K).
\]
There are absolute \(C,\delta_0>0\) such that, for \(0<\delta<\delta_0\),
\[
 1-6\delta-C\delta^{4/3}\ \le\ Y_-(1-\delta)\ \le\
 1-6\delta+C\delta^2 .                                            \tag{1}
\]
In particular the missing lower boundary has one-sided slope exactly \(6\) at \((1,1)\). The lower bound is uniform over all convex bodies, including bodies without smooth or strictly convex boundary. No global identification of the missing curve or second-order asymptotic is claimed.

**Original scope and priority.** [Blaschke (1916), pp. 121–125](https://eudml.org/doc/145477) asks for the simultaneous ranges of \(V,S,M\); [Croft–Falconer–Guy, A21, pp. 33–34](https://dokumen.pub/unsolved-problems-in-geometry-unsolved-problems-in-intuitive-mathematics-1nbsped-9781461269625-9781461209638.html) gives the above normalization and singles out the minimum \(y\) on \(8/\pi^2<x<1\). See also [Hernández Cifre–Tárraga, §1.1](https://webs.um.es/mhcifre/preprints/tarraga%20dual_blaschke.pdf#page=3) for this same missing boundary, as opposed to a diagram for a different triple of invariants. The upper boundary \(y=x^2\) is the classical Minkowski inequality with cap-body equality; a flat disk gives the rightmost zero \((8/\pi^2,0)\). [Groemer, Math. Z. 86, 361–364](https://geodesic.mathdoc.fr/item/MZ_1964__86_170348/) gives a global lower parabola \(y\ge(\pi/8)x(x-8/\pi^2)\), not tangent at the ball (see the [readable reproduction, pp. 64–65](https://tesiunamdocumentos.dgb.unam.mx/ppt1997/0232828/0232828.pdf#page=77)). Sliced spheres, including several disjoint cuts, are the classical test family of Hadwiger and [Bieri](https://doi.org/10.1007/BF02038462), also discussed by [Sangwine–Yager (1989)](https://doi.org/10.2307/2325209). Their use is not new; the main point is the universal matching lower asymptotic. A focused search found no previous all-body tangent of slope \(6\). The parabola through \((0,0),(8/\pi^2,0),(1,1)\) discussed in this literature has slope \((2-8/\pi^2)/(1-8/\pi^2)>6\), so cannot itself be the exact missing boundary near the ball.

## 1. Support-function deficits

Scale \(K\) so \(M=4\pi\), and translate it to suppress the degree-one terms of its support function \(h=1+u\) on \(S^2\). The mean of \(h\) is \(1\), by the standard mixed-volume formula \(M=\int_{S^2}h\,d\sigma\). Here and below \(\sigma\) is surface area, not probability. First treat smooth support functions with positive curvature-radius tensor, put \(Q_f=\nabla^2f+fI\) on the tangent planes, and set
\[
 E(f)=\int\big(\tfrac12|\nabla f|^2-f^2\big),\qquad T(f)=\int f\det Q_f .
\]
The constraints are \(I+Q_u\ge0\) and \(u\) orthogonal to degrees zero and one. The support parametrization gives \(S=\int\det(I+Q_u)\) and \(3V=\int(1+u)\det(I+Q_u)\). The cofactor of \(Q_f\) is divergence-free: \(Q_f\) is Codazzi by the unit-sphere curvature identity, and in dimension two \(\operatorname{cof}Q_f=(\operatorname{tr}Q_f)I-Q_f\). Integrating the determinant identity \(2\det Q_u=(\operatorname{cof}Q_u):Q_u\) by parts then gives \(\int\det Q_u=\tfrac12\int u\,\operatorname{tr}Q_u=-E(u)\). Also \(\int\operatorname{tr}Q_u=0\) and \(\int u\operatorname{tr}Q_u=-2E(u)\). Thus exactly
\[
 \delta=1-x=E(u)/(4\pi),\qquad
 y=1-3\delta+T(u)/(4\pi).                                       \tag{2}
\]
On degrees \(\ge2\), the spherical eigenvalue is at least \(6\), so \(E(f)\asymp\|f\|_{H^1}^2\).

Uniform bounds on the diameter and on the Lipschitz norm of \(h\) follow from \(M=4\pi\). Indeed, \(M\) is monotone and a segment of length \(D\) has support integral \(\pi D\), so \(\operatorname{diam}K\le4\). Translate first by a point of \(K\); then \(h\) has bounded Lipschitz norm and subtracting its degree-one part preserves a uniform bound. A Lipschitz function with such bound and height \(s=\|u\|_\infty\) has \(|u|\ge s/2\) on a cap of radius \(c s\). Hence \(s^6\le C\|u\|_4^4\). By \(H^1(S^2)\hookrightarrow L^4(S^2)\) this gives
\[
                         \|u\|_\infty\le C E(u)^{1/3}.           \tag{3}
\]

## 2. A uniform lower estimate for the cubic term

Write \(D(A,B)=\tfrac12(\operatorname{cof}A):B\), the polarized \(2\times2\) determinant. The trilinear form \(\mathcal T(f,g,h)=\int fD(Q_g,Q_h)\) is symmetric: symmetry in the last two entries is immediate, and integration by parts using \(\operatorname{div}\operatorname{cof}Q_g=0\) exchanges the first and third entries. In particular
\[
 \mathcal T(f,g,h)=\tfrac12\int
 \big(gh\,\operatorname{tr}Q_f-\langle \nabla g,(\operatorname{cof}Q_f)\nabla h\rangle\big),
 \qquad
 |\mathcal T(f,g,h)|\le C\|f\|_{C^2}\|g\|_{H^1}\|h\|_{H^1}.      \tag{4}
\]
For \(f=g=h=q\), expand \(\operatorname{cof}Q_q=(\Delta q+q)I-\nabla^2q\). Integration by parts in \(q^2\Delta q\) and \(\Delta q|\nabla q|^2\) gives the exact identity
\[
 T(q)=\int\big(q^3-\tfrac32 q|\nabla q|^2
                         +\tfrac32\nabla^2q[\nabla q,\nabla q]\big).       \tag{5}
\]

Let \(p=P_{\le L}u\), \(q=u-p\), \(E=E(u)\) and \(A=E(p)\); then \(E(q)=E-A\). With orthonormal harmonics \(Y_{\ell m}\) and \(\lambda_\ell=\ell(\ell+1)\), the sum \(\sum_m|\nabla^jY_{\ell m}|^2\) is constant on the sphere and bounded by \(C(2\ell+1)(1+\lambda_\ell)^j\) for \(j=0,1,2\). For \(j=2\) this follows by integrating the Bochner identity, \(\int|\nabla^2Y_{\ell m}|^2=\lambda_\ell(\lambda_\ell-1)\). Cauchy–Schwarz with weights \(1+\lambda_\ell\) and summation to \(L\) therefore give
\[
 \|p\|_{C^2}\le C L^2\sqrt A,\qquad
 \int|\nabla q|^2\le 2\big(1+C L^{-2}\big)(E-A).                 \tag{6}
\]
The second bound follows by the eigenvalue gap \(\lambda_{\ell}\ge\lambda_{L+1}\) in \(q\).

The convexity constraint gives
\[
 \nabla^2q\ge
             -\big(1+C\|p\|_{C^2}+\|u\|_\infty\big)\,I .
\]
By (5), using also \(\|q\|_\infty\le\|u\|_\infty+\|p\|_{C^2}\), this yields
\[
 T(q)\ge-\tfrac32\int|\nabla q|^2-C(\|u\|_\infty+\|p\|_{C^2})(E-A).
\]
The difference \(T(u)-T(q)\) has at least one argument \(p\) in every polarized term. Bound it in absolute value by \(C\|p\|_{C^2}E\) using (4). Combining (3) and (6),
\[
 T(u)+3E\ge 3A-C E L^{-2}-C E^{4/3}-C E L^2\sqrt A
             \ \ge -C(E L^{-2}+E^{4/3}+E^2L^4).
\]
The last step completes the square in \(\sqrt A\), retaining the positive low-mode term before absorbing the mixed error. Taking \(L=\lceil E^{-1/6}\rceil\) for small positive \(E\) proves \(T(u)\ge-3E-CE^{4/3}\). This and (2) give the lower bound in (1). For arbitrary \(K\), approximate the support function by positive rotational convolution and add a vanishing ball, then rescale and translate as above. The convex approximation is Hausdorff, \(V,S,M\) are continuous, and the proved estimate has the same constants for all approximants. This transfers the estimate to each \(K\).

## 3. Sharpness with many shallow cuts

For a single cut of height \(t>0\) from a unit ball, the planar face replaces a spherical cap. The losses in \(S,V\) are \(\pi t^2,\pi t^2(1-t/3)\). Set \(\alpha=\arccos(1-t)\). The support function becomes \(\cos(\alpha-\theta)\) in normals at polar angle \(0\le\theta<\alpha\), and remains \(1\) elsewhere. Thus the loss in \(M\) is
\[
 2\pi\int_0^\alpha [1-\cos(\alpha-\theta)]\sin\theta\,d\theta
   =2\pi(1-\cos\alpha-\alpha\sin\alpha/2)
   =4\pi(t^2/12+O(t^3)).
\]
For \(m\) cuts of the same height with disjoint closed normal caps, all three losses add. For volume, a point removed by two cuts would project radially onto both open sphere caps. Each new face disk is uncut by the other planes since its rim satisfies all other half-space inequalities. For the support integral, the single-cut supporting rim point remains feasible and a normal outside all cut caps still supports at its unit-sphere point. Therefore, with \(D=mt^2\) and \(D,t\to0\),
\[
 x=1-D/12+O(mt^3+D^2),\qquad
 y=1-D/2+O(mt^3+D^2).                                          \tag{7}
\]

For each \(m\) choose \(m\) directions with angular distance at least \(m^{-1/2}\). A maximal separated set with this distance covers the sphere by caps of radius \(m^{-1/2}\), each of area at most \(\pi/m\), so supplies enough directions. Fix \(a=1/100\). For all \(0\le t\le a/m\), the caps of radius \(\alpha\le2\sqrt t\) are then disjoint. At \(t=a/m\) equation (7) gives \(1-x\ge a^2/(24m)\) for sufficiently large \(m\), whereas \(1-x=0\) at \(t=0\). For a specified small deficit \(\delta>0\), take \(m=\lfloor a^2/(48\delta)\rfloor\) and find \(t\in(0,a/m]\) with \(1-x=\delta\) by continuity. Uniformly in this interval \(mt^3+D^2=o(D)\) as \(m\to\infty\), hence \(D\asymp\delta\), and \(t=O(\delta)\). Equation (7) now gives \(y=1-6\delta+O(\delta^2)\). Finally, the centered class with \(M=4\pi\) is Hausdorff compact by the diameter bound; at \(x>8/\pi^2\) a limit at fixed \(x\) cannot be flat. This justifies using a minimum in the theorem.
