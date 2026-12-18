# The Strong Hall conjecture fails near the equilateral angle

**Theorem.** There is \(\varepsilon_0>0\) such that for every fixed \(0<\varepsilon<\varepsilon_0\), the unit disk is not a local maximizer of the probability that the largest angle of three iid uniform points is at most \(\pi/3+\varepsilon\). The competitors may be centrally symmetric, real-analytic, positively curved convex bodies of the same area, arbitrarily close to the disk in \(C^k\) for every fixed \(k\). In fact the radial functions
\[
 \rho_\tau(\theta)=\sqrt{1+2\tau\cos(4\theta)}
\tag{1}
\]
are strictly better for all sufficiently small nonzero \(\tau\) (depending on \(\varepsilon\)).

This disproves [Gabriel Khan, *Hall's conjecture on extremal sets for random triangles*, §1.5, Conjecture 5](https://arxiv.org/pdf/1704.05913#page=6), for the literal convex class. It does not disprove Hall's original acute-triangle conjecture (threshold \(\pi/2\)). Khan notes the failure of the strong form for *nonconvex* regions using three separated disks and discusses a weak-local planar Fourier check for thresholds \([\pi/2,\pi)\) [after Theorem 1](https://arxiv.org/pdf/1704.05913#page=15); neither yields the convex counterexamples below. Targeted searches of the named conjecture and of near-equilateral planar shape comparisons found no exact earlier counterexample.

## 1. The exact equilateral boundary-pair limit

Identify the plane with \(\mathbb C\), let \(B\) be the unit disk, and write \(H_\varepsilon(x,y,z)\) for the indicator that the maximal angle is at most \(\pi/3+\varepsilon\). Choices on coincident triples do not affect the integrals. For \(x\ne y\) use \(z=x+q(y-x)\), with \(dz=|x-y|^2dq\). For \(\Im q>0\), the angle \(\alpha\) at \(x\) and \(\beta\) at \(y\) give
\[
 q=e^{i\alpha}\frac{\sin\beta}{\sin(\alpha+\beta)},\qquad
 dq=\frac{\sin\alpha\sin\beta}{\sin^3(\alpha+\beta)}\,d\alpha\,d\beta .
\tag{2}
\]
The first equality is the sine law and the second is the polar Jacobian, differentiating the modulus with respect to \(\beta\) at fixed \(\alpha\). This is a bijective description of the upper half-plane by \(\alpha,\beta>0,\ \alpha+\beta<\pi\). The lower half-plane uses the reflected chart.

If \(0<\varepsilon<\pi/6\), the allowable angle pairs form a triangle given by \(\alpha,\beta\le\pi/3+\varepsilon\) and \(\alpha+\beta\ge2\pi/3-\varepsilon\), of area \(9\varepsilon^2/2\). The factor in (2) tends uniformly on it to \(2/\sqrt3\). Thus the two allowed shape patches each have area \((3\sqrt3+o(1))\varepsilon^2\), are concentrated at \(q=e^{\pm i\pi/3}\), and have combined area \(O(\varepsilon^2)\).

For boundary points \(u,v\in S^1\) with angular separation \(0<\theta\le\pi\), the two candidate equilateral points are
\[
 z_\pm=(u+v)/2\ \pm\ (\sqrt3/2)i(v-u).
\]
Their distances from the origin are the unordered pair \(\big|\cos(\theta/2)\pm\sqrt3\sin(\theta/2)\big|\). The plus choice exceeds 1 for every such \(\theta\), and the minus choice is below 1 exactly for \(0<\theta<2\pi/3\), with equality only at \(2\pi/3\). Since the limiting points off the boundary are eventually wholly inside or wholly outside for the shrinking shape patches, the boundary-pair kernel \(K_\varepsilon(u,v)=\int_B H_\varepsilon(u,v,z)dz\) obeys
\[
 \varepsilon^{-2}K_\varepsilon(u,v)\ \longrightarrow\
 3\sqrt3\,|u-v|^2\mathbf1_{\{0<\theta<2\pi/3\}}
\tag{3}
\]
a.e. It is uniformly bounded after this rescaling by (2) and \(|u-v|\le2\).

Let \(\lambda_l(\varepsilon)\) be the degree-\(l\) cosine Fourier multiplier of \(K_\varepsilon\) with probability circle measure (also the sine multiplier). With \(T=2\pi/3\), (3) gives
\[
 \varepsilon^{-2}\lambda_l(\varepsilon)\ \longrightarrow\
 \frac{6\sqrt3}{\pi}\int_0^T(1-\cos\theta)\cos(l\theta)\,d\theta.
\]
The two needed integrals are
\[
 \begin{array}{c|c}
 l&\displaystyle\int_0^T(1-\cos\theta)\cos(l\theta)\,d\theta\\ \hline
 1&5\sqrt3/8-\pi/3\\[2pt]
 4&7\sqrt3/40 .
 \end{array}
\]
The difference (degree 4 minus degree 1) is \(\pi/3-9\sqrt3/20>0\). In particular \(\lambda_4(\varepsilon)>\lambda_1(\varepsilon)\) for every sufficiently small positive \(\varepsilon\).

## 2. The positive second variation gives actual convex counterexamples

Fix such an \(\varepsilon>0\), and write \(F(E)=\int_{E^3}H_\varepsilon\) and \(G(x)=\int_{B^2}H_\varepsilon(x,y,z)dy\,dz\). The function \((x,y)\mapsto\int_BH_\varepsilon(x,y,z)dz\) is continuous: for \(x\ne y\), apply dominated convergence to the affine change of variables in (2) over the bounded shape patches, since the preimage of \(\partial B\) is a circle of zero area; at \(x=y\) the total possible area is \(O_\varepsilon(|x-y|^2)\). Translating the two \(B\) factors by \(-h\) to express \(G(x+h)\) at fixed \(x\) shows
\[
 \nabla G(x)=-2\omega\int_{S^1}u\int_B H_\varepsilon(x,u,z)dz\,d\sigma(u),
 \qquad \omega=2\pi ,
\tag{4}
\]
with \(\sigma\) probability circle measure. Indeed the signed volume-coordinate shell of \(B-h\) is \(-h\cdot u+O(|h|^2)\); expand the two indicator factors, with the quadratic term \(O(|h|^2)\) because the kernel is bounded and the translated symmetric difference has area \(O(|h|)\). The two linear terms have the indicated derivative by continuity of the pair integral. The derivative is continuous by the same continuity, and \(G\) is radial by rotation invariance. At \(|x|=1\), (4) gives \(G_r'(1)=-2\omega\lambda_1(\varepsilon)\) by the first spherical mode \(u\mapsto x\cdot u\).

For the radial deformation (1), put \(f(u)=\cos4\theta\). The signed radial area coordinate \(s=(r^2-1)/2\) ends precisely at \(\tau f(u)\), so the area is exactly \(\pi\). The expansion of \(F(E_\tau)\) by the number of shell factors gives
\[
 F(E_\tau)-F(B)
 =3\omega^2\tau^2\big(\lambda_4(\varepsilon)-\lambda_1(\varepsilon)\big)
       \|f\|_{L^2(\sigma)}^2+o_\varepsilon(\tau^2).
\tag{5}
\]
For clarity, the linear-in-indicator term integrates \(3\omega G(r(s))\) over each signed interval, where \(r(0)=r'(0)=1\). Its constant term vanishes by \(\int f=0\), and its second term is \(3\omega G'_r(1)\tau^2\|f\|_2^2/2\). The term with two shell factors gives \(3\omega^2\tau^2\langle f,K_\varepsilon f\rangle+o(\tau^2)\) by the pair continuity on a compact neighborhood of the boundary. The cubic term is \(O(|\tau|^3)\) by boundedness. These give (5), which is positive for all sufficiently small nonzero \(\tau\); division by \(\pi^3\) gives the probability comparison.

Finally (1) is positive and real-analytic for small \(\tau\), and its polar curve is simple and centrally symmetric. It converges to the unit circle in \(C^k\) for every \(k\), and the curvature numerator \(\rho^2+2(\rho')^2-\rho\rho''\) remains strictly positive for small \(\tau\). Hence it bounds a positively curved convex body (the tangent winds once and its angle increases strictly). The body is not a disk since its radial function about its center is nonconstant. This completes the convex refutation.
