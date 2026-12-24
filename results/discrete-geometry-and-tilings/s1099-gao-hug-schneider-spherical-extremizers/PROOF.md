# Which spherical intrinsic volumes are extremized by balls?

Research manuscript. Independently checked internally; not externally refereed.

**Theorem.** In the unit sphere \(\mathbb S^n\), \(n\ge2\), take compact geodesically convex bodies in an open hemisphere, with prescribed positive \(n\)-volume. Use Gao–Hug–Schneider's notation \(V_j,U_j,W_j\). Then:

- \(U_j\) for \(1\le j\le n-1\), and \(W_j\) for \(0\le j\le n-1\), are uniquely minimized by spherical balls (up to isometry).
- \(V_{n-1}\), and \(V_{n-2}\) when \(n\ge3\), are uniquely minimized by spherical balls. \(V_{-1}\), and \(V_0\) when \(n\ge3\), are uniquely maximized by spherical balls.
- Every other nonconstant intrinsic volume, namely \(V_j\) for \(1\le j\le n-3\), admits a ball \(B_{r_*}\) at whose **same fixed volume** arbitrarily close analytic strictly convex bodies have both larger and smaller \(V_j\). Writing \(m=n-1\) and \(k=m-j\), the radius is determined by
\[
 \cot^2 r_*=\frac{k(k-1)}{(m-k)(k+1)}.
 \tag{1}
\]
In the \(C^2\) topology of smooth boundaries, at any fixed radius \(0<r<r_*\) there is instead a strict local minimum modulo isometries on the volume class, and at \(r_*<r<\pi/2\) a strict local maximum.
- \(V_n=U_n=W_n\) is fixed by the volume, \(U_0=1/2\), and \(V_0=1/2-V_2\) when \(n=2\); these are constant on the volume class and not uniquely extremized.

Thus this classifies the extremal property in the literal spherical question of Gao, Hug and Schneider, [*Intrinsic volumes and polar sets in spherical space*, Mathematicae Notae 41, 159–176 (2001/02), author PDF pp. 7–8](https://home.mathematik.uni-freiburg.de/rschnei/Gao.Hug.Schneider.pdf#page=7). Their definition of a functional minimal or maximal at balls quantifies over *each* fixed volume class, and they single out the unresolved basic volumes in dimension four. The positive Crofton comparisons were already known by Chen–Sun (2022) followed by approximation; the September 2026 Luo–Wei–Zhou adjacent comparisons give the nonsmooth rigidity argument below. The residual contribution is the negative classification of the intermediate basic volumes, with genuine same-volume cubic saddles and the sharp local transition. The hyperbolic Crofton analogue is prior [Wei–Zhang, arXiv:2611.41083, Theorem 1.1](https://arxiv.org/html/2611.41083v1#S1); it is not the asserted negative spherical result.

## 1. The positive branches and normalizations

For a smooth hypersurface \(\Sigma=\partial K\) write \(H_i\) for the normalized \(i\)-th elementary symmetric polynomial of its \(m=n-1\) outward principal curvatures, \(H_0=1\), and put \(I_i=\int_\Sigma H_i\,dA\). Write \(\beta_i=|\mathbb S^i|\). By equations (9)–(10), (14)–(15) and (17)–(20) of Gao–Hug–Schneider,
\[
 V_j=\frac{\binom m j}{\beta_j\beta_{m-j}}I_{m-j}\ (0\le j<n),\quad
 V_n=\frac{|K|}{\beta_n},\quad V_{-1}=\frac{|K^*|}{\beta_n},\quad
 U_j=\sum_{i\ge0}V_{j+2i},\quad W_j=\sum_{\ell=j}^n V_\ell,\quad
 \sum_{2i\le n}V_{2i}=\tfrac12,\quad \sum_{\ell=-1}^n V_\ell=1 .
\]
Only indices up to \(n\) occur in the sums. In particular \(W_j=U_j+U_{j+1}\) for \(j<n\), \(V_{n-1}=U_{n-1}\), \(V_{n-2}=U_{n-2}-V_n\), \(V_0=1/2-U_2\) and \(V_{-1}=1/2-U_1\).

[Chen–Sun, *Alexandrov–Fenchel type inequalities in the sphere*, Adv. Math. 397 (2022), Proposition 3.3](https://arxiv.org/pdf/2101.09419#page=10) already compare every spherical quermassintegral \(\mathcal A_i\) to that of a ball of the same volume for smooth convex bodies. [Luo–Wei–Zhou, arXiv:2609.13829, Theorem 1.1 and §2.3](https://arxiv.org/html/2609.13829v1#S2.SS3) additionally allow every fixed lower quermassintegral, in particular adjacent comparisons. In both sources the normalization is the same. Their index \(i\in[0,m-1]\) is a positive dimensional multiple of our \(U_{m-i}\); \(\mathcal A_{-1}\) is volume. This is the integral-geometric normalization in their §2.3. Directly, if \(a_i=\binom m i/(\beta_i\beta_{m-i})\), then \(a_{i+2}(i+2)=a_i(m-i)\) and \(a_1=1/\beta_n\). The first variation (2) below telescopes in the formula for \(U_{m-i}\) to \(a_i(m-i)\int H_{i+1}f\,dA\), proportional to their (2.16), with the remaining \(H_0\) term canceled by \(V_n'\) when it occurs. The constants agree by vanishing as a convex body shrinks in a gnomonic chart to a point.

Here the comparison itself extends from their smooth weakly convex domains to arbitrary spherical convex bodies by Hausdorff smoothing in a gnomonic chart and continuity of \(U_j\). For example Euclidean smooth strictly convex approximation in a chart strictly inside an open hemisphere comes back to smooth strictly geodesically convex approximation; positivity is preserved by the projective identification of supporting hyperplanes and their second-order contacts. Rigidity also extends without assuming smooth equality-case stability: for \(j<n-1\), if \(U_j(K)=U_j(B)\) at the same volume, compare \(U_j\) at fixed \(U_{j+1}\). The comparison radius of \(U_{j+1}(K)\) is at least the volume radius, while the \(U_j\) comparison forces it to be at most that radius, since the ball profiles are strictly increasing. All comparison radii are in the open range by inscribing and circumscribing balls of positive radii \(<\pi/2\). Iterate to equality for \(U_{n-1}\), which is spherical perimeter. The classical spherical isoperimetric equality case then forces a ball. In \(n=2\) the only nonconstant \(U_j\) besides volume is \(U_1\), already spherical perimeter. The displayed identities give all the claimed positive branches. In \(n=3\) the facts on \(V_0,V_1\) already appear explicitly in Gao–Hug–Schneider, author PDF p. 8.

## 2. Variational calculation

Let \(B\) denote the shape endomorphism (outward, positive on small balls). For a normal speed \(f\),
\[
 \delta |K|=\int_\Sigma f\,dA,\qquad
 \delta I_k=\int_\Sigma f\,\Phi_k(B)\,dA,\qquad
 \Phi_k(B)=(m-k)H_{k+1}(B)-kH_{k-1}(B).
 \tag{2}
\]
Terms with zero coefficients are omitted. Indeed, \(\delta B=-\nabla_\Sigma^2 f-f(B^2+\mathrm{Id})\) and \(\delta dA=(\operatorname{tr}B)f\,dA\). The Newton tensor \(D\sigma_k\) is divergence-free by Codazzi on a space form, so the integrated Hessian term vanishes. The identities \(\operatorname{tr}D\sigma_k=(m-k+1)\sigma_{k-1}\) and \(D\sigma_k:B^2=\sigma_1\sigma_k-(k+1)\sigma_{k+1}\) give (2) after dividing by \(\binom m k\).

On the ball of radius \(r\) put \(c=\cot r\); \(B=c\,\mathrm{Id}\). For every symmetric \(M\), the elementary symmetric polynomial expands as
\[
 H_i(c\,\mathrm{Id}+sM)
 =c^i+i c^{i-1}H_1(M)s+\binom i2 c^{i-2}H_2(M)s^2+O(s^3).
 \tag{3}
\]
Consequently, writing \(D_k(c)=(m-k)(k+1)c^k-k(k-1)c^{k-2}\), we have \(D\Phi_k(c\,\mathrm{Id})[M]=D_k(c)H_1(M)\). The Lagrangian \(I_k-\Phi_k(c\,\mathrm{Id})|K|\) is stationary on the ball. Its quadratic form is
\[
 D_k(c)\int_\Sigma \left(\frac{|\nabla_\Sigma f|^2}{m}-(1+c^2)f^2\right)dA .
 \tag{4}
\]
On zero-mean \(f\) this has the sign of \(D_k(c)\), except for infinitesimal center changes, the first harmonics. For \(2\le k\le m-1\) this sign is positive at \(r<r_*\), negative at \(r>r_*\), and the whole quadratic term vanishes at (1).

## 3. An exact fixed-volume cubic saddle

Assume \(2\le k\le m-1\), fix \(r=r_*\), and use round angular coordinates \(\theta\in\mathbb S^m\) at the center. Let \(Q=\operatorname{diag}(m,-1,\ldots,-1)\) on \(\mathbb R^{m+1}\) and \(f(\theta)=\theta^\top Q\theta\). It has zero mean. Consider geodesic radial graphs \(r_s(\theta)=r+s f(\theta)+b(s)\), where \(b(s)\) is the small analytic scalar making the volume exactly that of \(B_r\). The implicit derivative in \(b\) is \(\beta_m\sin^m r>0\), and \(b(0)=b'(0)=0\). Both signs of sufficiently small \(s\) give analytic strictly convex bodies in the same open hemisphere: after gnomonic projection they are \(C^2\)-small radial deformations of a strictly convex Euclidean sphere.

Put \(M=\delta B|_0=-\sin^{-2}r(D^2_{\mathbb S^m}f+f\,\mathrm{Id})\). At the critical radius the first-order term of \(\Phi_k\) vanishes as a function of the entire matrix, not only along this variation. Substituting (1) in the second-order coefficient from (3) yields
\[
 \Phi_k(B_s)-\Phi_k(c\,\mathrm{Id})
  =s^2\,k(k-1)c^{k-3}H_2(M)+O(s^3).
\]
There is no contribution from the unknown second derivative of the endomorphism because the entire first derivative is zero. Applying (2) to the exactly volume-preserving family, whose normal speed is \(f+O(s)\), gives
\[
 I_k(K_s)-I_k(B_r)
   = \frac{s^3}{3}k(k-1)c^{k-3}
       \int_{\partial B_r} f\,H_2(M)\,dA+O(s^4).
 \tag{5}
\]
To determine the coefficient, let \(Q_T\) be the compression to \(\theta^\perp\). The round Hessian is \(D^2 f=2Q_T-2f\,\mathrm{Id}\), so \(N=D^2f+f\,\mathrm{Id}=2Q_T-f\,\mathrm{Id}\). With \(q_2=\theta^\top Q^2\theta\), \(\operatorname{tr}Q_T=-f\) and \(\operatorname{tr}Q_T^2=\operatorname{tr}Q^2-2q_2+f^2\). Therefore
\[
 m(m-1)H_2(N)=(m-1)(m+4)f^2+8q_2-4\operatorname{tr}Q^2.
\]
Under probability round measure, \(\mathbb E f^3=8\operatorname{tr}Q^3/[(m+1)(m+3)(m+5)]\) and \(\mathbb E(fq_2)=2\operatorname{tr}Q^3/[(m+1)(m+3)]\), by the second and third Gaussian quadratic moments followed by dividing by the independent radial moments. Since \(\operatorname{tr}Q^3=m^3-m>0\), \(\mathbb E[f H_2(N)]>0\). Also \(H_2(M)=\sin^{-4}r H_2(N)\). Thus (5) has a strictly positive cubic coefficient and the two signs of \(s\) prove the exact same-volume obstruction.

## 4. Strict \(C^2\) local extrema on either side

Here \(n,m,k,r\) are fixed and \(D_k(c)\ne0\). This section upgrades (4) from a one-path variation to an actual neighborhood result. Let \(F(s)=\int_0^s\sin^m u\,du\). For \(K\) sufficiently \(C^2\)-close to \(B_r\), choose its nearby radial center so that
\[
 \rho(\theta)=F(r_K(\theta))-F(r),\qquad
 \int_{\mathbb S^m}\rho\,d\theta=0,\qquad
 \int_{\mathbb S^m}\theta\rho\,d\theta=0.
 \tag{6}
\]
The first equation for the mean is the volume constraint. For the first harmonics, view the last integral as a map of the center in a transported tangent frame. At the ball its derivative in a center displacement \(a\) is \(-\sin^m r\int\theta(\theta\cdot a)\,d\theta\), nonsingular. The radial graph and its center derivative depend continuously on the \(C^2\) perturbation by the transverse ray intersection, so a nearby root follows by the finite-dimensional inverse theorem (or its uniform contraction proof).

Interpolate \(r_t=F^{-1}(F(r)+t\rho)\), \(0\le t\le1\). Put \(\eta=\|\rho\|_{C^2}\); the whole family is \(O(\eta)\)-close in \(C^2\) and preserves volume. Pull functions back to \(\mathbb S^m\). The radial speed has normal part \(g=\dot r_t\langle\partial_r,\nu_t\rangle\) and tangential part \(T\). Since \(\dot r_t=\rho/F'(r_t)\), \(\ddot r_t=-(F''/F')\dot r_t^2\), and
\(\langle\partial_r,\nu_t\rangle=(1+\sin^{-2}r_t|\nabla_{\mathbb S^m}r_t|^2)^{-1/2}\),
uniformly in \(t\) one has
\[
 g=\sin^{-m}r\,\rho+O_{H^1}(\eta\|\rho\|_{H^1}),\quad
 |T|\le C\eta|\rho|,\quad |g_t|\le C(\rho^2+|\rho||\nabla\rho|).
\]
Indeed the angle factor and its angular derivative are near \(1,0\) in \(C^0\), and differentiating it in \(t\) uses only the first angular derivatives of \(r_t,\dot r_t\).

For clarity on the derivative order, write \(P_t=D\Phi_k(B_t)\), a linear combination of divergence-free Newton tensors. Differentiating (2) for the Lagrangian, including its tangential transport, and integrating \(g\nabla_T\Phi_k+g(\Phi_k-\Phi_k(c\,\mathrm{Id}))\operatorname{div}T\) by parts, gives
\[
 \mathcal L''(t)=\int_{\Sigma_t}
 \Big(P_t(\nabla g,\nabla g)-g^2 P_t:(B_t^2+\mathrm{Id})
   +(\Phi_k(B_t)-\Phi_k(c\,\mathrm{Id}))
            [g_t-\nabla_T g+(\operatorname{tr}B_t)g^2]\Big)\,dA_t .
\]
Thus no derivatives of curvature occur in the estimate. We have \(P_t=(D_k(c)/m)\mathrm{Id}+O(\eta)\), \(B_t=c\,\mathrm{Id}+O(\eta)\), and \(\Phi_k(B_t)-\Phi_k(c\,\mathrm{Id})=O(\eta)\). The induced metric and area are uniformly close to those at \(r\), so
\[
 \mathcal L''(t)
 =D_k(c)\sin^{-m-2}r
      \int_{\mathbb S^m}\left(\frac{|\nabla\rho|^2}{m}-\rho^2\right)d\theta
   +O(\eta\|\rho\|_{H^1}^2).
\]
The eigenvalue \(2(m+1)\) for degree two and (6) bound the displayed quadratic integral below by a fixed positive multiple of \(\|\rho\|_{H^1}^2\). Integrate with weight \(1-t\), since \(\mathcal L'(0)=0\). The sign is strict and equals the sign of \(D_k(c)\) unless \(\rho=0\), i.e. \(K\) is the ball after the allowable center change. This proves the stated local transition, without asserting a global phase diagram at each intermediate volume.

## Priority

The original author PDF pp. 7–8 separates the three series and explicitly phrases the question for every fixed volume. The author-linked [KIT bibliography](https://publikationen.bibliothek.kit.edu/en/1000185348) records the issue year as 2001 (elsewhere bibliographies cite 2001/02 or 2002); volume and pages are unambiguous. Chen–Sun's Proposition 3.3 and the recent spherical AF preprint's Theorem 1.1 and §2.3 concern the monotone Crofton quermassintegrals, not the intermediate individual Steiner coefficients. The original GHS theorem already gives \(U_1\) and \(V_{-1}\), hence also \(W_0\), in all dimensions. The recent hyperbolic result in the parallel setting is independently credited above. Exact searches for the intermediate \(V_j\) ball failure/saddle, the original authors and all-spherical-family comparison, including the modern problem databases and accessible research ledgers, did not locate a prior negative classification. Third-order degeneracy (5), not the known positive AF input, is the central proof here.
