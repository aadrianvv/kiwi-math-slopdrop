# Hyperbolic Pál nonattainment even among reduced vertex-transitive simplices

**Theorem.** For every \(d\ge3\) and every \(w>0\), the infimum of hyperbolic volume among compact, vertex-transitive **reduced simplices** in \(\mathbb H^d\) of minimal Lassak width **exactly** \(w\) is zero. In fact there is an explicit family \(K_{\varepsilon,w}\) with
\[
  \operatorname{vol}_{\mathbb H^d}(K_{\varepsilon,w})\sim c_d\,\varepsilon^{d-2},
  \qquad
  \operatorname{diam}(K_{\varepsilon,w})=2\log(1/\varepsilon)+O_{d,w}(1),
\]
where \(0<c_d<\infty\) is independent of \(w\) for this family.

[Böröczky–Freyer–Sagmeister, *Pál's Isominwidth Problem in the Hyperbolic Space*, Theorem 1.2](https://link.springer.com/article/10.1007/s12220-025-02258-z) already show zero volume infimum among arbitrary convex bodies of width at least \(w\); their §3 also discusses particular reduced rhombi. The strengthening is the exact-width simplex class with both reducedness and vertex transitivity. It uses the [inverse-Gram width formula and transitivity criterion](../lassak-hyperbolic-simplices-exact-reducedness-and-width.md). No horoconvexity assumption or assertion in dimension two is made.

## 1. A width-calibrated transitive family

Let \(n=d+1\), let \(V={\bf1}^{\perp}\subset\mathbb R^n\), and set \(z_j=e_j-{\bf1}/n\) for \(0\le j<n\). The first real Fourier plane \(E\subset V\) is spanned by the vectors of entries \(\cos(2\pi j/n)\) and \(\sin(2\pi j/n)\), and let \(F=V\ominus E\), of dimension \(d-2>0\). Write \(P_0,P_E,P_F\) for the orthogonal projections of \(\mathbb R^n\) onto the constant line, \(E,F\), respectively. For \(0<\varepsilon<1\) set
\[
  L_\varepsilon=P_E+\varepsilon P_F,\qquad
  \sigma_\varepsilon^2=\frac2n+\varepsilon^2\frac{d-2}{n},
  \qquad u_j^\varepsilon=\sigma_\varepsilon^{-1} L_\varepsilon z_j.
\]
The \(u_j^\varepsilon\) are unit, span \(V\), and sum to zero. The cyclic shift commutes with \(L_\varepsilon\) and acts transitively on them. Their limit roster in \(E\) is a regular \(n\)-gon of unit radius and has no collisions.

Let \(K_{\varepsilon,r}\) be the Klein simplex with vertices \(r u_j^\varepsilon\), \(0<r<1\). These are affinely independent because \(L_\varepsilon\) is invertible on \(V\). The cyclic action is isometric in the hyperbolic ball and vertex-transitive, hence the simplex is reduced. In hyperboloid coordinates \(x_j=(r u_j^\varepsilon,1)/\sqrt{1-r^2}\); the Lorentz inverse Gram is
\[
  J_{\varepsilon,r}=(1-r^2)
      \left(\frac{\sigma_\varepsilon^2}{r^2}P_E+
            \frac{\sigma_\varepsilon^2}{r^2\varepsilon^2}P_F-\frac1n P_0\right).
\]
Indeed the vertex-direction Gram is \(\sigma_\varepsilon^{-2}(P_E+\varepsilon^2P_F)\), and the all-ones matrix is \(nP_0\). The inverse-Gram width formula gives \(\sinh^{-2}w(K_{\varepsilon,r})=\max_S {\bf1}_S^{\mathsf T}J_{\varepsilon,r}{\bf1}_S\) over nonempty proper masks \(S\). For fixed \(\varepsilon\) it is continuous, tends to infinity as \(r\downarrow0\) (test any singleton), and to zero as \(r\uparrow1\). Each mask value, while positive, is a strictly decreasing function of \(r\), as both positive factors in the formula \((1-r^2)(A_S/r^2-B_S)\) decrease. Thus every exact \(w>0\) determines a unique \(r=r_{\varepsilon,w}\).

For completeness put \(m_n=\max_S\|P_F{\bf1}_S\|^2>0\), positive by testing singleton masks since \(F\ne0\). Uniformly for \(0<r<1\) the displayed maximum is
\[
 \frac{(1-r^2)\sigma_\varepsilon^2}{r^2\varepsilon^2}
       \bigl(m_n+O_d(\varepsilon^2)\bigr).
\]
This follows termwise by the finite mask formula and is uniform even at the two limits in \(r\). Accordingly \(r_{\varepsilon,w}\to1\), and
\[
   1-r_{\varepsilon,w}^2\sim
    \frac{\sinh^{-2}w}{(2/n)m_n}\,\varepsilon^2 .
\]
The maximum distance is attained at a vertex pair: in hyperboloid coordinates a normalized positive convex combination can only decrease the positive evaluation \(-\langle x,y\rangle_L\) from its maximum at vertices, first in \(x\) and then in \(y\). The exact vertex formula
\(\cosh d(x_i,x_j)=(1-r^2 u_i^\varepsilon\cdot u_j^\varepsilon)/(1-r^2)\) and disjointness of the limit roster therefore give the asserted diameter.

## 2. Integrable ideal caps and the volume law

The Klein volume density in \(V\) is \((1-|q|^2)^{-(d+1)/2}\), obtained from the hyperboloid map \(q\mapsto (q,1)/\sqrt{1-|q|^2}\). On the fixed Euclidean simplex \(S_0=\operatorname{conv}\{z_j\}\), the affine map \(q=r L_\varepsilon z/\sigma_\varepsilon\) has determinant \(r^d\varepsilon^{d-2}/\sigma_\varepsilon^d\). Write \(z=\sum_j\lambda_j z_j\) in barycentric coordinates. Because the limit ideal vertices are distinct, there is a uniform \(\kappa>0\) with \(1-u_i^\varepsilon\cdot u_j^\varepsilon\ge\kappa\) for all \(i\ne j\) and small \(\varepsilon\). For \(r=r_{\varepsilon,w}\ge1/2\) this gives
\[
 1-|q|^2
  \ \ge\ r^2\!\left(1-\left|\sum_j\lambda_j u_j^\varepsilon\right|^2\right)
  \ \ge\ \frac{\kappa}{4}\bigl(1-\max_j\lambda_j\bigr).
\]
In the middle expression expand the square to obtain at least \(\kappa(1-\sum_j\lambda_j^2)\), and use \(\sum_j\lambda_j^2\le\max_j\lambda_j\).

The ideal corner caps \(\{\lambda_i>1-\eta\}\) are disjoint for \(\eta<1/2\). The first inequality controls the entire near-ideal portion by these caps: \(1-|q|^2<\kappa\eta/4\) forces membership in one of them. At height \(t=1-\lambda_i\) in a cap, the remaining barycentric simplex has \((d-1)\)-volume proportional to \(t^{d-1}\), so the pulled-back density contributes at most \(C_d t^{(d-3)/2}\,dt\). This uniform integrable bound holds also in the ideal limit \(r=1\). Outside the caps the pulled-back densities are bounded. Dominated convergence (equivalently truncate these disjoint caps, then let \(\eta\downarrow0\)) now gives
\[
 \varepsilon^{2-d}\operatorname{vol}_{\mathbb H^d}(K_{\varepsilon,w})
   \longrightarrow
 (2/n)^{-d/2}\int_{S_0}
       \left(1-\frac{|P_E z|^2}{\,2/n\,}\right)^{-(d+1)/2}\,dz
   \ =:\ c_d .
\]
The corner bound proves finiteness, and the integral is positive on the simplex interior. This constant depends only on the indicated cyclic family and \(d\), not on \(w\). Since \(d-2>0\), the volumes tend to zero despite fixed positive width, compactness of each body, and reducedness.
