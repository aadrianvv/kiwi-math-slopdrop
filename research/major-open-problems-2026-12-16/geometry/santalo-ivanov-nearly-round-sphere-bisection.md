# Quantitative local maximality of the round sphere for the area-bisecting curve

**Scope.** The unit round metric \(g_0\) on \(S^2\) is a strict local maximizer, modulo diffeomorphism, of the length of the shortest curve dividing the surface area into two equal parts. This holds in a full \(C^{2,\alpha}\) neighborhood among area-\(4\pi\) metrics, without central symmetry (or a curvature hypothesis in the estimate). In fact it holds uniformly for all area fractions in a fixed open interval about \(1/2\), and the conclusion is witnessed by one embedded circle with a quantitative quadratic gain. This is a local answer to the *surface* question in [Croft–Falconer–Guy (1991), A26, printed p.37](https://dokumen.pub/unsolved-problems-in-geometry-unsolved-problems-in-intuitive-mathematics-1nbsped-9781461269625-9781461209638.html), attributed there to Santaló, and to [Ivanov's 2013 question](https://mathoverflow.net/questions/129773/isoperimetric-inequality-on-a-riemannian-sphere) for Riemannian two-spheres. It does not settle the convex-surface question globally, or Ivanov’s general Riemannian question that allows disconnected boundaries. Ivanov points out that the single-loop bound on arbitrary metrics is false, using a long thin tripod. The single-loop conclusion asserted here is local near the round metric. Ivanov notes that Pu settles the antipodally symmetric metric case globally. The [Bogosel–Oudet paper, Remark 4.2, p.131](https://ems.press/content/serial-article-files/36673#page=37) describes numerical evidence in the convex-surface setting, not this comparison theorem. The planar *interior* shortest fence of Esposito–Ferone–Kawohl–Nitsch–Trombetti and the Wang–Wang perturbation theorem concern a different distance/area pair, not intrinsic closed surfaces.

## 1. Statement and normalization

There are absolute \(c,\eta,\epsilon_0>0\) such that the following holds. Use normalized round measure \(\mu=dA_0/(4\pi)\). Suppose \(g=(1+f)^2g_0\), where \(\|f\|_{C^2}\le\epsilon_0\), \(\int (1+f)^2d\mu=1\), and \(\int x f(x)d\mu(x)=0\). For each \(|t|\le\eta\), a round-coordinate small circle bounds a topological disk of \(g\)-area \(2\pi(1-t)\) and has \(g\)-length at most
\[
2\pi\sqrt{1-t^2}-c\|f\|_{L^2(\mu)}^2.
\tag{1}
\]
The first term is the isoperimetric profile of the round metric at that area. The gauge assumptions lose no sufficiently close metric, as explained in §4.

For \(-1<s<1\), call \(G_s f(u)\) the average of \(f\) over the round circle \(u\cdot x=s\), and set \(T_t f=\int_t^1G_s f\,ds\), \(D_t=\partial_tG_t\). In the parametrization \(x=su+\sqrt{1-s^2}\,v\) with \(v\in S^1\subset u^\perp\), \(dA_0=d\phi\,ds\). In particular \(\|G_s\|_{2\to2}\le1\) by Jensen and rotation invariance, \(\|T_t\|_{2\to2}\le1-t\), and the means of \(G_s f,T_t f,D_t f\) are respectively \(\int f,(1-t)\int f,0\). Differentiating this parametrization gives uniform \(C^0\) bounds for the first two \(s\)-derivatives of \(G_s f\) by \(C\|f\|_{C^2}\) on \(|s|\le3/4\).

## 2. Expand only after choosing exact area

Write \(\epsilon=\|f\|_{C^2}\), \(r=\sqrt{1-t^2}\); primes denote derivatives in \(t\). For each \(u\), choose the unique \(\tau=t+\delta(u)\) whose \(g\)-area above it is \(2\pi(1-t)\). It satisfies exactly
\[
\int_t^{t+\delta(u)} G_s(1+f)^2(u)\,ds
=B(u):=2T_t f(u)+T_t(f^2)(u).
\tag{2}
\]
Since \(1-C\epsilon\le G_s(1+f)^2\le1+C\epsilon\), for \(|t|\le1/2\) we have \(|\delta|\le C|B|\), \(\|\delta\|_\infty\le C\epsilon\), and \(\|\delta\|_2\le C\|f\|_2\). Also \(\|\delta-2T_t f\|_2\le C\epsilon\|f\|_2\), first from \(|\delta-B|\le C\epsilon|\delta|\), then from the \(L^2\) contraction applied to \(f^2\). Expanding (2) one step further gives
\[
\delta=2T_t f+T_t(f^2)-4(G_t f)(T_t f)+R_A,\qquad
\|R_A\|_1\le C\epsilon\|f\|_2^2.
\tag{3}
\]
Indeed replace \(G_s(1+f)^2\) by \(1+2G_t f+G_t(f^2)\) at cost \(C\epsilon\delta^2\). The \(G_t(f^2)\delta\) term is bounded in \(L^1\) by \(\|G_t(f^2)\|_2\|\delta\|_2\le C\epsilon\|f\|_2^2\); replacing \(\delta\) by \(2T_t f\) in the \(G_t f\) product costs the same. Thus in addition \(\|\delta-2T_t f\|_1\le C\|f\|_2^2\), using positivity for the \(L^1\) norm of \(T_t(f^2)\).

The exact length of the selected circle, divided by \(2\pi\), is
\(\sqrt{1-(t+\delta)^2}(1+G_{t+\delta} f)\). Taylor expansion at \(t\) gives
\[
\frac{\ell(u)}{2\pi}
=r+rG_t f+r'\delta+(r'G_t f+rD_t f)\delta+\frac{r''}{2}\delta^2+R_L,
\qquad
\|R_L\|_1\le C\epsilon\|f\|_2^2.
\]
Here the pointwise error is \(O(\epsilon\delta^2+|\delta|^3)\). The \(L^\infty\) bound \(C\epsilon\) for the coefficient \(r'G_t f+rD_t f\) permits replacing \(\delta\) by \(2T_t f\) at the desired \(L^1\) error using the strengthened \(L^1\) estimate, without requiring any \(L^2\) operator bound for \(D_t\). Similarly replace \(\delta^2\) by \(4(T_t f)^2\) using the \(L^2\) estimate above. Finally apply (3) to \(r'\delta\). The normalization \(\int f=-\|f\|_2^2/2\) cancels the terms \(r'[2(1-t)\int f+(1-t)\|f\|_2^2]\). All together,
\[
\mathbb E_\mu\frac{\ell(u)}{2\pi}
=r-\frac r2\|f\|_2^2+
2\langle T_t f,(rD_t-r'G_t)f\rangle
+2r''\|T_t f\|_2^2+O(\epsilon\|f\|_2^2).
\tag{4}
\]

## 3. The quadratic term is coercive near half area

On spherical harmonics of degree \(l\), \(G_t,D_t,T_t\) act by \(P_l(t),P_l'(t),J_l(t):=\int_t^1P_l(s)\,ds\), respectively, by zonal spherical averaging. Orthogonality then gives the coefficient of the squared norm of the \(l\)-component in (4):
\[
Q_l(t)=-r/2+2(rP_l'-r'P_l)J_l+2r''J_l^2.
\]
For \(l\ge1\), the Legendre differential equation gives \(J_l=r^2P_l'/L_l\), \(L_l=l(l+1)\), so
\[
Q_l(t)/r=-\tfrac12
+\frac{2[(1-t^2)(P_l')^2+tP_lP_l']}{L_l}
-\frac{2(P_l')^2}{L_l^2}.
\tag{5}
\]
At \(t=0\) the even degrees \(l\ge2\) have \(Q_l(0)=-1/2\). For odd \(l=2k+1\), \(k\ge1\),
\[
\frac{P_l'(0)^2}{L_l}
=\frac{2k+1}{2k+2}\left(\frac{\binom{2k}{k}}{4^k}\right)^2
\le\frac{3}{16}.
\]
The ratio of consecutive expressions is \((2k+3)(2k+1)/[(2k+4)(2k+2)]<1\). Hence \(Q_l(0)\le-1/8\) for all \(l\ge2\).

There is a common \(\eta>0\) with \(Q_l(t)\le-1/16\) for all \(l\ge2\) and \(|t|\le\eta\). For this uniform conclusion, the integral formula
\[
P_l(t)=\pi^{-1}\int_0^\pi(t+i\sqrt{1-t^2}\cos\phi)^l\,d\phi
\]
gives \(|P_l(t)|\le C/\sqrt l\), \(|P_l'(t)|\le C\sqrt l\) uniformly on \(|t|\le1/2\); the integrand base has squared modulus \(1-(1-t^2)\sin^2\phi\), and its \(t\)-derivative is uniformly bounded there. In particular (5) tends to \(-1/2\) uniformly as \(l\to\infty\), and the remaining finitely many degrees use continuity. The degree-one part vanishes by the gauge; the constant part has squared norm \(\|f\|_2^4/4\) and bounded coefficient, hence is negligible. Choosing \(\epsilon_0\) sufficiently small, (4) gives \(\mathbb E_\mu \ell\le2\pi r-c\|f\|_2^2\). Some direction therefore gives (1). At half area this is one simple closed curve, not a disconnected boundary.

## 4. Full local metric interpretation

A small conformal reparametrization imposes the degree-one gauge. Namely, let \(M_a\) be the time-one map of the round conformal vector field \(\nabla_{g_0}(a\cdot x)\), write \(M_a^*g_0=\lambda_a^2g_0\), and replace \(1+f\) by \((1+f\circ M_a)\lambda_a\). The derivative in \(a\) of its degree-one moment at \((a,f)=(0,0)\) is \(-I/3\), since \(\operatorname{Hess}_{g_0}(a\cdot x)=-(a\cdot x)g_0\). The finite-dimensional implicit function theorem with \(f\) as parameter gives small \(a\) and a still-small \(C^2\) perturbation. Hence equality is possible only for a metric isometric to the round metric.

For clarity, the conformal-coordinate hypothesis also follows for every smooth metric sufficiently close to \(g_0\) in \(C^{2,\alpha}\), \(0<\alpha<1\). Apply the Banach inverse function theorem to \((X,v)\mapsto e^{2v}\Psi_X^*g_0\), with \(X\) a small \(C^{3,\alpha}\) vector field orthogonal to the round conformal Killing fields, \(\Psi_X(x)=\exp^{g_0}_x X(x)\), and \(v\in C^{2,\alpha}\). The trace-free part of the linearization is the elliptic conformal Killing operator. Its adjoint kernel consists of divergence-free trace-free symmetric tensors, i.e. real parts of holomorphic quadratic differentials, which vanish on \(S^2\): in a stereographic complex coordinate their coefficient is entire and \(O(|z|^{-4})\). Thus the trace-free operator is bijective on the prescribed kernel complement by elliptic Fredholm theory, and the scalar \(v\) then supplies the trace. This gives \(g=e^{2v}\Psi_X^*g_0\), hence the required conformal form after pulling back by \(\Psi_X^{-1}\). For smooth \(g\) the conformal diffeomorphism is smooth by elliptic regularity, or a strict \(C^2\) competitor curve can be smoothed and its area adjusted. This proves a strict local comparison for the intrinsic isoperimetric profile, not a claim about the global extremum or the shortest closed geodesic.
