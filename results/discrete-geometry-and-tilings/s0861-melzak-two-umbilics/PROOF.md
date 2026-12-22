# Exactly two umbilics on an analytic surface of constant width

**Theorem.** The minimum number of umbilics on a \(C^3\) convex surface of constant width in \(\mathbb R^3\) is **two**. There are real-analytic, strictly positively curved constant-width bodies arbitrarily close to a Euclidean ball with exactly two umbilics, at the opposite polar normals.

This answers [Melzak, *Problems connected with convexity* (1965), Problem (17), printed p. 568](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/D8F67E2AFD2A9E1FF5474D2EA1D6DEDD/S0008439500054874a.pdf/problems_connected_with_convexity.pdf#page=4) in its exact stated constant-width class. The lower bound is a simple antipodal argument, **not** the general Carathéodory conjecture. The construction uses a nonrotational second-order correction to remove the entire equatorial umbilic circle of a preliminary odd zonal perturbation. Targeted searches for Melzak (17), exact two umbilics at constant width, and neighboring Carathéodory constructions gave no exact prior; priority remains provisional.

## 1. Lower bound and the radius tensor

Let \(\Sigma\) be a \(C^3\) boundary of a constant-width convex body, of width \(w>0\), and \(n(x)\) its exterior unit normal. If \(y\) maximizes the opposite support direction \(-n(x)\), then \((x-y)\cdot n(x)=w\); also \(|x-y|\le w\), since every distance is bounded by the width in the direction of the segment. Therefore \(y=x-wn(x)\), it is unique, and its exterior normal is \(-n(x)\). The map \(a(x)=x-wn(x)\) is a \(C^2\) involution of \(\Sigma\), with no fixed points. In the common ambient tangent plane of \(x\) and \(a(x)\),
\[
            D a_x=I-w Dn_x,\qquad Dn_{a(x)}\,D a_x=-Dn_x .
\]
It is invertible by the involution. Hence if \(Dn_x\) is scalar, so is \(Dn_{a(x)}\). There is at least one umbilic because otherwise the larger-principal-curvature eigendirection gives a continuous line field on the topological sphere \(\Sigma\); the line field lifts to a nowhere-zero vector field by simple connectedness, contradicting the hairy-ball theorem. The antipodal pair gives at least two.

For the construction we use the standard inverse normal representation \(X(u)=h(u)u+\nabla_{S^2}h(u)\). A positive support candidate with \(D^2_{S^2}h+hI\) strictly positive definite has convex one-homogeneous extension (its Euclidean Hessian off 0 is positive on the tangential subspace and zero radially; approximate through-origin lines by parallel ones). Its differentiability gives unique support points \(X(u)\), and the derivative \(D X|_{u^\perp}=D^2_{S^2}h+hI\) is positive definite, with eigenvalues the principal radii. In particular \(X\) is the inverse Gauss map of a strictly positively curved surface (distinct non-antipodal normals cannot share a gradient of this extension, because their joining segment would have positive tangential Hessian; opposite normals cannot share a point for a body with interior). The umbilics are exactly the zeros of the trace-free spherical Hessian of \(h\).

## 2. An explicit odd polynomial perturbation

Write \(s=u_3=\cos\theta\), \(\zeta=u_1+i u_2=\sqrt{1-s^2}\,e^{i\phi}\), where \(\theta\) is colatitude. In the orthonormal meridian/azimuth frame, the difference of the diagonal entries and twice the off-diagonal entry of the spherical Hessian of \(f\), respectively, are
\[
  A[f]=(1-s^2)f_{ss}-\frac{f_{\phi\phi}}{1-s^2},\qquad
  B[f]=-2f_{s\phi}-\frac{2s}{1-s^2}f_\phi
             \quad (|s|<1).                                         \tag{1}
\]
For example the two diagonal entries before subtracting are
\(f_{\theta\theta}\) and \(f_{\phi\phi}/\sin^2\theta+\cot\theta\,f_\theta\); the cross entry is \((f_{\theta\phi}-\cot\theta\,f_\phi)/\sin\theta\). Substitution gives (1).

Let \(C=\cos(5\phi)\), \(S=\sin(5\phi)\), and define on the whole unit sphere
\[
 \begin{split}
 f_0&=s^3,\\
 f_1&=\bigl(\operatorname{Re}\zeta^5-\tfrac15\operatorname{Im}\zeta^5\bigr)/24
        +s^2\bigl(\operatorname{Re}\zeta^5+\operatorname{Im}\zeta^5\bigr)/12,\\
 f_2&=s\,\operatorname{Im}\zeta^{10}/120,\qquad
 f_\varepsilon=f_0+\varepsilon f_1+\varepsilon^2 f_2 .
 \end{split}                                                        \tag{2}
\]
Every term is odd under \(u\mapsto-u\). The support \(h(u)=1+\eta f_\varepsilon(u)\), for small enough \(\eta>0\), is positive and has strictly positive radius tensor by \(C^2\)-closeness to 1. Its width is \(h(u)+h(-u)=2\). These are polynomial sphere functions, so the resulting surface is real analytic.

For \(f_0\), \(A=6s(1-s^2)\) and \(B=0\). To inspect the equatorial region, denote the zeroth and second \(s\)-jets of \(f_1\) at \(s=0\) by \(F,G\); the first jet vanishes. Directly from (2),
\[
                  F=(C-S/5)/24,\qquad G=(5S-C)/24 .
\]
Consequently \(G-F''=C\) and \(G'+F'=C\), primes denoting \(\phi\)-derivatives. Writing \(L=\sin(10\phi)/120\), the first \(s\)-jet of the odd-in-\(s\) term \(f_2\) at the equator is \(L\), and \(L'=(C^2-1/2)/6\). Uniformly for \(|s|\le1/4\), the smooth Taylor expansions give
\[
 \begin{split}
 A[f_\varepsilon]&=6s(1-s^2)+\varepsilon(C+O(s^2))+O(\varepsilon^2),\\
 B[f_\varepsilon]&=-2\varepsilon s\,C-2\varepsilon^2 L'
                        +O(\varepsilon |s|^3+\varepsilon^2s^2).
 \end{split}
\]
The \(s\)-derivative of \(A[f_\varepsilon]\) on this band is uniformly positive for small \(\varepsilon\), and its signs at the two ends are opposite. Its unique zero for each \(\phi\) therefore satisfies \(s_\varepsilon(\phi)=-\varepsilon C/6+O(\varepsilon^2)\) uniformly. Along that zero set,
\[
    B[f_\varepsilon] (s_\varepsilon(\phi),\phi)
       =\frac{\varepsilon^2C^2}{3}
          -\frac{\varepsilon^2(C^2-1/2)}3+O(\varepsilon^3)
       =\frac{\varepsilon^2}{6}+O(\varepsilon^3)>0 .
\]
Thus no umbilic survives the equatorial band for sufficiently small \(\varepsilon>0\).

Outside the band and off the poles, \(A[f_0]\) has magnitude at least \(\tfrac32(1-s^2)\). The two perturbations have trace-free spherical Hessians bounded there by a constant times \(1-s^2\): in the smooth planar coordinates \(u_1,u_2\) near either pole, the first vanishes to order at least 5 and the second to order at least 10, so their second derivatives in any bounded orthonormal frame are \(O((1-s^2)^{3/2})\) and \(O((1-s^2)^4)\) respectively. Away from poles the bound follows by compactness. A sufficiently small \(\varepsilon\) leaves \(A[f_\varepsilon]\) nonzero off the poles in this region. At each pole \(D^2_{S^2}f_0\) is scalar by rotational invariance and both perturbation Hessians vanish. The only two zeros of the trace-free Hessian are therefore exactly the poles. Since the positive radius tensor of \(h\) has the same trace-free vanishing set, these give exactly the claimed two umbilics.
