# Ordinary convexity of every annular harmonic-level length does not detect curvature sign

Proof draft, 18 December 2026; independently checked by a second internal reader. [Adamowicz–Veronelli, Remark 3.4, p. 16](https://d-nb.info/1250135419/34#page=16) asks for the converse to a log-convexity theorem but phrases the condition as convexity of \(L(t)\) itself. This note addresses the literal ordinary-convexity reading. The [separate logarithmic converse](adamowicz-veronelli-bic-log-convex-curvature-converse.md) holds for closed surfaces of bounded integral curvature.

**Theorem.** Every closed oriented hyperbolic surface admits a smooth conformal metric \(g\) which has positive Gaussian curvature somewhere, but for which every nondegenerate harmonic Dirichlet annulus between Jordan curves with distinct constant boundary values has a convex length function \(L(t)\). In fact \(L''(t)>0\) at all interior values. At a nonrectifiable boundary the length is interpreted as \(+\infty\), as appropriate for the convex extension to the closed value interval.

## 1. A vector-field criterion

Let \(M\) be a smooth oriented Riemannian surface. Suppose there are a smooth vector field \(X\) and \(\tau>0\) such that at every point, for every unit vector \(T\),
\[
 \langle\nabla_T X,T\rangle - |X|^2 \ge K+\tau .
 \tag{1}
\]
Here \(K\) is the Gaussian curvature. Let \(u\) be harmonic on an annulus with distinct constant boundary values. Conformal uniformization of the annulus makes \(u\) affine in the logarithmic radius. Thus its gradient is nonzero and each interior level is a smooth simple closed curve. Put \(w=1/|\nabla u|\) on that curve, write \(s\) for its arclength and \(\nabla_T T=kN\) for its geodesic-curvature vector with a unit normal \(N\). The length-variation identity [Adamowicz–Veronelli, Lemma 2.6, Eq. (14)](https://link.springer.com/article/10.1007/s00526-021-02109-z) gives
\[
 L''(t)=\int_{\{u=t\}}\big[(w')^2+k^2w^2-Kw^2\big]\,ds .
 \tag{2}
\]
Indeed \(|\nabla|\nabla u||^2/|\nabla u|^4=|\nabla w|^2\), and the normal component of \(\nabla w\) has squared magnitude \(k^2w^2\) by writing \(\Delta u=\operatorname{div}(|\nabla u|\nabla u/|\nabla u|)=0\).

Along any smooth closed curve, integration by parts gives
\[
 \int w^2\langle\nabla_T X,T\rangle\,ds
 =-\int\big[2ww'\langle X,T\rangle+w^2 k\langle X,N\rangle\big]\,ds
 \le\int\big[(w')^2+k^2w^2+|X|^2w^2\big]\,ds .
\]
For the inequality use \(2|ww'\langle X,T\rangle|\le (w')^2+w^2\langle X,T\rangle^2\) and \(|k\langle X,N\rangle|\le k^2+\langle X,N\rangle^2/4\). Equations (1) and (2) yield \(L''(t)\ge\tau\int w^2\,ds>0\).

## 2. A compactly supported positive-curvature bump

Start with a closed hyperbolic surface \((M,g_0)\) and choose a sufficiently small embedded geodesic disk of radius \(2R\) about \(o\). Write \(r\) for its hyperbolic radius, so the metric is \(dr^2+\sinh^2r\,d\theta^2\). Fix smooth profiles \(0\le H,J\le1\) on the nonnegative line, with \(H=1\) near zero and supported in \(s<1/2\), and \(J\not\equiv0\) supported in \(1/2<s<3/4\). Set
\[
 q_R(r)=-(1+\epsilon)H(r/R)+b_RJ(r/R),
 \qquad
 b_R=(1+\epsilon)\frac{\int_0^R H(r/R)\sinh r\,dr}
                             {\int_0^R J(r/R)\sinh r\,dr}.
\]
For \(0<\epsilon\le1\), both integrals before the factor \(1+\epsilon\) are comparable to \(R^2\) with constants from the fixed profiles, so \(b_R=O(1)\). Its choice gives zero radial mass. Define \(f_R\) by
\[
 f_R'(r)=\frac{\int_0^r q_R(s)\sinh s\,ds}{\sinh r},\qquad
 f_R(r)=-\int_r^R f_R'(s)\,ds
\]
inside \(R\), and zero outside. It vanishes for \(r\ge3R/4\); near zero its derivative is \(-(1+\epsilon)\tanh(r/2)\), so its radial extension is smooth there. Its hyperbolic Laplacian is \(q_R\), \(\|f_R\|_\infty=O(R^2)\) and \(\|\nabla^0 f_R\|_\infty=O(R)\), uniformly for the stated \(\epsilon\). For \(g=e^{2f_R}g_0\),
\[
 K=e^{-2f_R}(-1-q_R)\le \epsilon e^{2\|f_R\|_\infty},\qquad
 K(o)=\epsilon e^{-2f_R(o)}>0 .
\]
Outside the support \(K=-1\). Thus one can make the positive curvature arbitrarily small without assuming nonpositivity anywhere in the bump.

Let \(X=a\,\chi(r/R)r\partial_r\) in the disk, extended by zero, with a fixed smooth cutoff \(0\le\chi\le1\) equal to one for \(s\le1\) and zero for \(s\ge2\). In \(r\le R\) its hyperbolic deformation tensor has eigenvalues \(a\) and \(ar\coth r\), both at least \(a\). The conformal change adds \(X(f_R)\) to the quadratic form on unit vectors: this is immediate from \(\mathcal L_X g=e^{2f_R}(\mathcal L_X g_0+2X(f_R)g_0)\). The added term is \(O(aR^2)\). Everywhere \(|X|_g^2=O(a^2R^2)\). In \(R\le r\le2R\) the metric is hyperbolic and the same radial deformation tensor has eigenvalues \(a(\chi+s\chi')\) and \(a\chi r\coth r\) with \(s=r/R\); its lower bound is \(-Ca\) for a constant independent of \(R\). Outside the cutoff, \(X=0\) and \(K=-1\).

Choose \(a>0\) with \(Ca<1/4\), then \(0<\epsilon<a/16\), then \(R\) small. For \(r\le R\), the three estimates just given ensure \(\langle\nabla_T X,T\rangle\ge3a/4\), \(|X|^2\le a/8\), and \(K\le a/8\). For \(r\ge R\) we have \(\langle\nabla_T X,T\rangle\ge-1/4\), \(|X|^2\le1/4\), and \(K=-1\). Thus (1) holds globally with \(\tau=\min(a/2,1/2)>0\).

## 3. Rough Jordan endpoints

For arbitrary Jordan-boundary annuli, uniformization extends the parameterization continuously and homeomorphically to both boundary circles; see the Osgood–Carathéodory extension used in [Adamowicz–Veronelli, proof of Theorem 3.2 after Eq. (24)](https://d-nb.info/1250135419/34#page=18). The strict interior calculation needs no boundary smoothness. To identify its convex extension at a finite-length boundary, choose a topological annular collar surrounding that Jordan curve (a Jordan curve on an oriented surface is bicollared) and uniformize the collar to a planar round annulus. The level circles near the boundary are now given by a planar holomorphic map \(F\) of a source circular collar, continuous and injective at the actual boundary. By inversion in the source one may take the relevant radius to tend up to one. The smooth metric in the planar target is \(\lambda(z)|dz|\) with \(\lambda>0\) continuous on a compact neighborhood of the boundary curve.

Write \(f(\theta)=F(e^{i\theta})\) for the boundary trace. If \(\lambda\)-length is finite, then \(f\) has bounded variation because \(\lambda\) is bounded away from zero there. Splitting the Laurent series of \(F\) into its nonnegative part, holomorphic in the disk, and its negative part, holomorphic across the outer unit circle, gives
\[
 F(re^{i\cdot})=P_r*f+E_r,\qquad \|\partial_\theta E_r\|_\infty\longrightarrow0 ,
\]
where \(P_r\) is the normalized Poisson kernel. In fact the nonnegative part is exactly its boundary Poisson extension and the negative part and its boundary Poisson extension converge to the same trace in \(C^1\). The variation of \(P_r*f\) is bounded by the convolution \(P_r*|df|\), so uniform convergence of \(F(re^{i\cdot})\) to \(f\) and the Poisson approximate identity yield
\[
 \limsup_{r\uparrow1}\int\lambda(F(re^{i\theta}))|\partial_\theta F(re^{i\theta})|\,d\theta
 \le\int \lambda(f)\,d|df| .
\]
The reverse inequality for the liminf is lower semicontinuity of metric length under uniform convergence (take finite partitions). Hence the interior length converges to the actual finite endpoint length. If the latter is infinite, lower semicontinuity forces divergence. Therefore the convexity extends to the closed value interval, also in the extended-value convention, and no rough Jordan annulus is omitted.

This counterexample does not contradict the logarithmic converse. The ordinary and logarithmic formulations of Remark 3.4 lead to different answers even for smooth closed surfaces.
