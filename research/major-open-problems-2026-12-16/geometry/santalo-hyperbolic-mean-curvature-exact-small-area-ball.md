# Geodesic balls uniquely solve Santaló's hyperbolic problem at small area

**Theorem.** There is an absolute \(A_0>0\) such that every compact geodesically convex body \(K\subset\mathbb H^3\) of curvature \(-1\), with boundary area \(0<A<A_0\), satisfies
\[
           M(K)\ \ge\ \sqrt{16\pi A+4A^2}.
\]
Here \(M=\int_{\partial K}(\kappa_1+\kappa_2)\,dA\), extended by continuity to nonsmooth bodies, and equality holds exactly for the geodesic ball of area \(A\). Lower-dimensional compact convex sets can also be admitted using the continuous area and curvature functionals; none is a minimizer at positive small area. No regularity or horo-convexity condition is imposed. Scaling gives the corresponding interval \(|a|A<A_0\) in curvature \(a<0\).

**Scope and priority.** [Santaló (1963), p. 137, last paragraph following (3.14)](https://inmabb.criba.edu.ar/revuma/pdf/v21n3/p131-137.pdf#page=7) asks for the negative-curvature counterpart of his sphere-sharp inequality; his curvature integral is half of the trace convention used here. That assertion for *all* areas is false by Naveira–Solanes (see [Hong, §2.1](https://arxiv.org/html/2606.01771v5#S2.SS1)), and [Ge–Wang–Wu, Theorem 6.1 as cited by Hong](https://arxiv.org/html/2606.01771v5#S1) proves the inequality for horo-convex bodies. [Ghomi–Spruck](https://doi.org/10.1093/imrn/rnad114) and [Hong's sharp area-and-volume bound](https://arxiv.org/html/2603.19646v3) give different inequalities, not this fixed-area comparison. [Hong, Question 5.7, first bullet](https://arxiv.org/html/2606.01771v5#S5) explicitly asks even whether small-area minimizers tend to spheres after rescaling. The theorem gives exact spherical minimizers for the entire small-area regime; the full fixed-area minimization problem, including the large-area minimizers, is left open. A focused search found no previous unrestricted small-area result.

## 1. Klein identities, with the normalization fixed

In the Klein unit ball write \(x\) for the Euclidean coordinate and \(h\) for the Euclidean support function of \(K\). Put
\[
 F(s)=\int_0^s(1-t^2)^{-2}\,dt,\qquad
 M(K)-2V_{\mathbb H}(K)=2\int_{S^2}F(h(u))\,d\sigma(u).             \tag{1}
\]
This is the hyperplane Crofton quermassintegral, with \(\sigma(S^2)=4\pi\). For clarity, one can verify (1) directly. First assume a smooth positive Euclidean curvature-radius tensor. In the hyperboloid model the outward unit normal, parametrized by the Euclidean Gauss direction \(u\), is \(N=(h,u)/\sqrt{1-h^2}\) in Minkowski coordinates; the boundary point has Klein coordinate \(x=h u+\nabla h\). The metric of \(N\) pulled back to the round sphere is
\((1-h^2)^{-1}g_{S^2}-(1-h^2)^{-2}dh^2\), so its area is \(\sqrt{1-|x|^2}(1-h^2)^{-3/2}d\sigma=\kappa_1\kappa_2\,dA_{\mathbb H}\), by the hyperbolic Gauss map. Under support variation \(\dot h\), the outward hyperbolic speed is \(\dot h/\sqrt{(1-|x|^2)(1-h^2)}\), since the Klein dual metric is \((1-|x|^2)(I-xx^{\mathsf T})\). The variation of \(M-2V_{\mathbb H}\) is twice the integral of speed times \(\kappa_1\kappa_2\): the trace mean-curvature variation has factor \(2\kappa_1\kappa_2+2\), and the \(2V_{\mathbb H}\) term removes the extra \(2\). Hence its derivative is \(2\int\dot h(1-h^2)^{-2}\,d\sigma\). The identity at a centered Klein ball of radius \(s\) follows from \(M=8\pi s/(1-s^2)\), \(V_{\mathbb H}=2\pi(s/(1-s^2)-\operatorname{arctanh}s)\). Interpolate supports with such a ball to prove (1).

The Klein volume is \((1-|x|^2)^{-2}dx\); its area density on a Euclidean tangent plane with outer unit normal \(\nu\) is
\[
                    \frac{\sqrt{1-(x\cdot\nu)^2}}{(1-|x|^2)^{3/2}}.       \tag{2}
\]
Both follow by restricting the Klein metric \((1-|x|^2)^{-1}I+(1-|x|^2)^{-2}xx^{\mathsf T}\). All formulas extend by convex approximation in a compact Klein chart. In particular, continuity of \(A,M\) also follows by computing the smooth exterior parallel area as \(A\cosh(2t)+(M/2)\sinh(2t)+2\pi(\cosh(2t)-1)\), by the outward Jacobi fields and Gauss–Bonnet. Integrating gives parallel volumes; two fixed nonzero distances have independent coefficients of \(A,M\) and recover them from continuous volumes. For a smooth body this is the usual area and trace mean curvature, and for convex limits it gives the same continuous extension.

## 2. A relative Euclidean estimate

Consider a Euclidean convex body \(L\) with support \(h_L=1+u\) of mean one and zero first spherical harmonic (Steiner point at the origin). Set \(E=\int_{S^2}(\tfrac12|\nabla u|^2-u^2)\,d\sigma\), and use \(S_e,V_e\) for its Euclidean area and volume. The degree-two eigenvalue gap gives \(E\asymp\|u\|_{H^1}^2\), and
\[
                         S_e=4\pi-E,\qquad |3V_e-4\pi|\le C E          \tag{3}
\]
for small \(E\). Here is a direct proof of the estimate used. For smooth support put \(Q_u=\nabla^2u+uI\); \(\operatorname{cof}Q_u\) is divergence-free on the unit sphere. Expanding \(\det(I+Q_u)\) and integrating by parts gives \(S_e=4\pi-E\), \(3V_e=4\pi-3E+T(u)\) with \(T(u)=\int u\det Q_u\). The same integration by parts gives
\[
                T(u)=\int\big(u^3-\tfrac32u|\nabla u|^2
                                    +\tfrac32\nabla^2u[\nabla u,\nabla u]\big).
\]
Indeed \(2\det Q_u=(\operatorname{cof}Q_u):Q_u\) and \(\operatorname{cof}Q_u=(\Delta u+u)I-\nabla^2u\); integrate the terms \(u^2\Delta u\) and \((\Delta u)|\nabla u|^2\). Convexity yields \(\nabla^2u\ge-(1+u)I\), and uniform boundedness of \(u\) gives \(T(u)\ge-CE\). For the upper volume bound the radial function \(\rho\) satisfies \(\rho\le h_L\), so \(3V_e\le\int h_L^3=4\pi+O(E)\). Throughout, the diameter is at most \(4\) because the support integral \(4\pi\) dominates a diameter segment's support integral \(\pi\,\operatorname{diam}L\). Thus the support has a uniform Lipschitz bound, and small \(E\) implies \(\|u\|_\infty=o(1)\) by the \(L^2\) bound and the area of a cap about a maximum of \(|u|\). In particular \(\rho,h_L\in[1/2,2]\) for small \(E\). The identities and bounds extend via smooth rotational convolution of supports, adding a vanishing ball and renormalizing the mean. This approximates the support also in \(H^1\).

By (3), \(\int(h_L^3-\rho^3)=O(E)\); since \(h_L\ge\rho\ge1/2\) this implies \(\int(h_L-\rho)=O(E)\). It follows that
\[
 \left|\int(\rho-1)\right|+\int(\rho-1)^2\le CE,\quad
 \left|\int_{\partial L}(x\cdot\nu-1)\,dA_e\right|\le CE,\quad
 \int_{\partial L}|x-\nu|^2\,dA_e\le CE.                             \tag{4}
\]
For the middle bound use the divergence theorem and (3). For the last bound put \(\theta=x/|x|\) at almost every boundary point. The inner and outer ball bounds give \(\theta\cdot\nu\ge1/4\). The radial area formula is \(dA_e=\rho^2(\theta\cdot\nu)^{-1}d\sigma\), so \(\int_{\partial L}(1-\theta\cdot\nu)dA_e=S_e-\int_{S^2}\rho^2\,d\sigma=O(E)\). Now use \(|x-\nu|^2=(\rho-1)^2+2\rho(1-\theta\cdot\nu)\). These statements involve only the almost-everywhere unit normal, not a smooth curvature density.

For small \(R>0\), compare the hyperbolic functionals of the Klein body \(RL\) to those of the centered Klein ball \(B_R\). In (2) put \(z=x\cdot\nu\), \(w=|x-z\nu|^2\) for \(x\in\partial L\). Its rescaled area factor is
\[
 a_R(z,w)=\frac{\sqrt{1-R^2 z^2}}{(1-R^2(z^2+w))^{3/2}}
   =a_R(1,0)+\partial_z a_R(1,0)(z-1)+O(R^2[(z-1)^2+w]),
\]
uniformly on the bounded coordinate range, with \(\partial_z a_R(1,0)=O(R^2)\). The expression \((z-1)^2+w\) is exactly \(|x-\nu|^2\). Thus (3)–(4) give
\[
 A_{\mathbb H}(RL)=A_{\mathbb H}(B_R)-R^2 a_R(1,0)E+O(R^4 E).
                                                                         \tag{5}
\]
For volume, integrate \(R^3\int_0^\rho s^2(1-R^2s^2)^{-2}\,ds\) in the radial directions. Taylor expansion in \(\rho\) around \(1\), with uniformly bounded first two derivatives, and (4) yield \(|V_{\mathbb H}(RL)-V_{\mathbb H}(B_R)|\le C R^3 E\). Since \(F\) is convex on the nonnegative axis and \(h_{RL}\) has mean \(R\), (1) and Jensen give
\[
                          M(RL)\ge M(B_R)-C R^3E.                   \tag{6}
\]
The errors are relative to the actual shape deficit, not just pointwise \(O(R^2)\) comparison of the two metrics.

## 3. Every competitor that could beat the sphere enters this estimate

For an area \(A>0\), write \(m(A)=\sqrt{16\pi A+4A^2}\). Consider only \(K\) with \(M(K)\le m(A)\). First place any point of \(K\) at the Klein origin. By (1) and \(F(s)\ge s\) for \(s\ge0\), \(8\pi R\le M(K)\) for its mean support \(R\). The Euclidean diameter bound is \(4R\), hence the whole body at first placement lies in a Euclidean ball of radius \(O(\sqrt A)\).

We can now impose Steiner centering exactly by a hyperbolic isometry. For a Klein point \(c=O(\sqrt A)\), the Lorentz boost carrying \(c\) to the origin acts as
\[
 x\longmapsto
 \frac{x+(\gamma-1)\operatorname{proj}_{c}x-\gamma c}
      {\gamma(1-c\cdot x)},\qquad \gamma=(1-|c|^2)^{-1/2},
\]
with identity at \(c=0\). On the present ball this is \(x-c+O(A^{3/2})\) uniformly. If \(s(K)\) is the Euclidean Steiner point and \(K_c\) the boosted body, the support-integral formula for that point gives \(s(K_c)=s(K)-c+O(A^{3/2})\), continuously in \(c\). On the ball of sufficiently large fixed radius times \(A^{3/2}\) centered at \(s(K)\), the map \(c\mapsto c+s(K_c)\) takes values in that same ball. Brouwer's theorem supplies a fixed point, with \(s(K_c)=0\).

Use \(R\) now for the mean support after this centering and write \(K=RL\). We still have \(R\le m(A)/(8\pi)=O(\sqrt A)\). The rescaled Euclidean body \(L\) has support mean one, zero first harmonic, and lies in the radius-four ball by the diameter bound and Steiner containment. Formula (2) implies \(A=R^2 S_e(L)(1+O(R^2))\) uniformly, also by approximation for degenerate limits. Using \(R^2\le A(1+A/(4\pi))/(4\pi)\), this gives \(S_e(L)\ge4\pi-O(A)\). The identity \(E=4\pi-S_e(L)\) now gives small \(E\); small support deficit implies a positive inradius as in §2, so any such \(K\) is full-dimensional. Apply (5)–(6). For sufficiently small \(A\),
\[
                         A_{\mathbb H}(B_R)-A\ \ge\ \tfrac12 R^2 E.
\]
Along centered balls \(A_{\mathbb H}(B_s)=4\pi s^2/(1-s^2)\) and \(M(B_s)=8\pi s/(1-s^2)\), so \(dM/dA=(1+s^2)/s\ge1/R\) for \(s\le R\). Hence
\[
                  M(K)-m(A)\ge (R/2-C R^3)E.
\]
If \(E>0\) this contradicts the competitor assumption when \(A_0\) is small enough. If \(E=0\), the harmonic gap and centering give \(h_L\equiv1\), so \(K\) is the geodesic ball. This proves the theorem.
