# Arbitrary entire Dirichlet data on every ellipsoidal cylinder

**Theorem.** Let \(E=\{x\in\mathbb R^p:\sum_i x_i^2/a_i<1\}\), where \(p\ge2\) and every \(a_i>0\). For any holomorphic entire datum \(F\) on \(\mathbb C^{p+1}\), there is a holomorphic entire \(H\) with \(\Delta H=0\) and \(H=F\) on \(\partial E\times\mathbb R\). The construction is linear and continuous in the compact-open topology and depends only on the boundary trace. Every classical solution on the full infinite cylinder \(E\times\mathbb R\) is the restriction of an entire harmonic function. No distinct-axis or data-growth hypothesis is required. Here classical means harmonic inside and continuous up to the lateral wall with the indicated values.

This answers the arbitrary-entire-data question at the end of [Khavinson–Lundberg–Render (2017), §4, PDF pp. 6–7](https://arxiv.org/pdf/1602.02837#page=7). Their Theorem 1.1 constructs an entire solution for order less than one. They cite the planar strip and a dimension-four spherical indication for the unrestricted question. The planar strip itself is [their separate Canad. Math. Bull. theorem](https://doi.org/10.4153/CMB-2016-018-x). [Render–Aldaz, Fischer decompositions for entire functions and the Dirichlet problem for parabolas, §1, p. 6](https://repositorio.uam.es/bitstreams/365d3834-6b19-49ad-915e-17a4e14a9b4a/download#page=7) explicitly retain the unrestricted cylinder existence question; [Aldaz–Render, Results Math. 81 (2026), discussion following Theorem 2](https://arxiv.org/pdf/2404.16735#page=2) retain the wider question for nonhyperbolic quadratic hypersurfaces. Only elliptic cylinders are addressed here, not general paraboloids. The round case also has a [shorter Bessel-contour proof](khavinson-lundberg-render-circular-cylinder-arbitrary-entire-data.md); we do not need it below.

## 1. Confocal polar coordinates and the angular coercivity

Write \(a_*=\min_i a_i\), \(r_0=\sqrt{a_*}\), \(\delta_i=a_i-a_*\), \(d_i=r^2+\delta_i\), and set
\[
  x=A(r)\omega,\quad A(r)=\operatorname{diag}(\sqrt{d_i}),\quad
  \omega\in S^{p-1},\qquad W(r)=\frac{\det A(r)}r,\quad
  V(r,\omega)=r^2\sum_i\frac{\omega_i^2}{d_i}.
\]
The condition \(\sum_i x_i^2/(r^2+\delta_i)=1\) uniquely gives \(r>0\) wherever it is solvable. It covers the interior except for the focal set at \(r=0\) contained in \(\{x_i=0:\delta_i=0\}\), and it covers the full exterior with \(r>r_0\). This follows by strict decrease of the defining sum for nonzero \(x\), and by divergence at \(r=0\) if any minimum-axis coordinate is nonzero. The wall is \(r=r_0\). The volume element is \(WV\,dr\,d\omega\). Indeed the radial derivative \(rA^{-1}\omega\) is orthogonal to angular derivatives \(A\eta\), \(\eta\perp\omega\), its squared length is \(V\), and the area factor of the linear image of the sphere is \(\det A\,\|A^{-1}\omega\|\).

Let \(L_{ij}=\omega_i\partial_{\omega_j}-\omega_j\partial_{\omega_i}\), and let \(u(r,\omega)=U(A(r)\omega)\). The equation \((\Delta+\zeta^2)U=0\), for complex \(\zeta\), becomes
\[
 (Wu_r)'-W B(r)u+W\zeta^2 V(r)u=0,\qquad
 B(r)=-\sum_{i<j}\frac{r^2}{d_i d_j}L_{ij}^2.                       \tag{1}
\]
To see the angular metric explicitly, put \(D=A^2\) and \(X=\omega^{\mathsf T}D^{-1}\omega\). The angular metric is \(D\) restricted to \(\omega^\perp\), with inverse quadratic form at a tangent covector \(v\) equal to \(v^{\mathsf T}D^{-1}v-(v^{\mathsf T}D^{-1}\omega)^2/X\). Multiplying by \(V=r^2X\) gives \(\sum_{i<j}r^2(\omega_i v_j-\omega_j v_i)^2/(d_i d_j)\). The \(L_{ij}\) preserve sphere area and the coefficients depend only on \(r\); the radial inverse coefficient multiplied by \(WV\) is \(W\). These identities prove (1) in divergence form, and give the exact physical Dirichlet energy \(\int W(\|u_r\|_2^2+\langle Bu,u\rangle)\,dr\), with sphere area measure.

Let \(\Pi_n\) project onto spherical harmonics of degree \(n\), whose sphere Laplacian eigenvalue is \(-\lambda_n=-n(n+p-2)\). Each rotation generator, and hence \(B\), preserves these degrees. The multiplication operator \(V\) couples only \(n\) to \(n-2,n,n+2\): a quadratic times a homogeneous degree-\(n\) polynomial has spherical degree at most \(n+2\), the lower bound follows by self-adjointness, and parity excludes the odd differences. For \(0<r\le r_0\), on a single degree we have the crucial uniform form bound
\[
  \langle B(r)f_n,f_n\rangle
   \ge c_E\int V|\nabla_S f_n|^2
   \ge c_E(\lambda_n-p)\int V|f_n|^2.                              \tag{2}
\]
The first inequality uses that the inverse angular metric is at least \(1/\max_i d_i\) times the unit-sphere inverse metric. For the second, \(\int V|\nabla_S f_n|^2=\lambda_n\int V|f_n|^2+\frac12\int(\Delta_S V)|f_n|^2\), and \(\Delta_S V=2\sum_i r^2/d_i-2pV\). In particular (2) retains the *same* degenerating weight \(V\) as both the Helmholtz term and the physical volume. Replacing it by a constant all the way to the focal set would not give the needed estimate.

## 2. Analytic angular control at the wall

We prove a continuation estimate for *any* \(U\in C^\infty(\bar E)\) solving the Helmholtz equation in \(E\) with wall trace \(P|_{\partial E}\), \(P\) holomorphic entire on \(\mathbb C^p\). This includes \(P=0\) and even resonant frequencies. Write \(M=1+|\zeta|\) and \(\|P\|_L=\sup_{\|x\|_{\mathbb C^p}\le L}|P(x)|\). Constants below may depend on \(E,p\) and the displayed compact or angular exponent, not on \(U,P,\zeta\).

For each fixed \(S\ge0\), the angular wall trace \(g(\omega)=P(A(r_0)\omega)\) satisfies
\[
 \sum_n e^{2Sn}(1+n)^2\|\Pi_n g\|_2^2\le C_S\|P\|_{L_S}^2.         \tag{3}
\]
For a sufficiently large scalar circle \(|t|=\rho>e^{S+1}\), the degree-\(m\) Taylor coefficient of \(P(tA(r_0)\omega)\) has uniform bound \(\rho^{-m}\|P\|_{\rho\|A(r_0)\|}\) by Cauchy. It is the restriction of a degree-\(m\) homogeneous polynomial, so no spherical degree above \(m\) occurs. Summing \(m\ge n\) proves (3). Choose a smooth radial cutoff \(\chi\) which vanishes near \(0\) and equals \(1\) near \(r_0\). Let \(G(r,\omega)=\chi(r)g(\omega)\) and \(y=u-G\), so \(y(r_0)=0\).

For controls without angular weights, the physical energy identity from §1 and
\[
 \int_0^{r_0}W\|u\|_2^2\,dr\le C M^{C}\|U\|_{L^2(E)}^2             \tag{4}
\]
are sufficient. For (4), fix \(0<r_1<r_0\). For \(r\ge r_1\) use \(V\ge c>0\) and physical volume. For \(r\le r_1\) the image lies in a fixed compact subset of \(E\), and \(\sup|U|\le C M^C\|U\|_{L^2(E)}\) there by iterated interior Laplace estimates for \(\Delta U=-\zeta^2 U\) followed by Sobolev embedding. If \(m_*\) axes attain the minimum, \(W(r)\asymp r^{m_*-1}\), so this part is integrable.

Fix \(S\ge0\). In the following test first use the bounded angular multiplier \(Q_n=e^{S\min(n,J)}\), where \(J\) will tend to infinity. Split \(y=y_H+y_L\) at \(n=N_*\ge p+2\), with \(y_H\) consisting of \(n\ge N_*\). For an angular family \(f\), put
\[
 {\cal E}(f)=\int W(\|f_r\|_2^2+\langle Bf,f\rangle)\,dr,\qquad
 {\cal V}(f)=\sum_n\int W V|\Pi_n f|^2\,dr\,d\omega .
\]
Integrals here run to \(r_0\). The diagonal sum in \({\cal V}\) is deliberate. For any \(a,b\), the band property gives
\[
 \left|\int W\langle Va,Q^2 b\rangle\,dr\right|
 \le D_S{\cal V}(Qa)^{1/2}{\cal V}(Qb)^{1/2},
 \qquad D_S=3e^{2S}.                                               \tag{5}
\]
Indeed each contributing pair has \(Q_n/Q_m\le e^{2S}\); use Cauchy–Schwarz in the positive measure \(WV\,dr\,d\omega\) and then sum a band matrix with at most three positions per row and column. By (2), \({\cal E}(Qy_H)\ge c N_*^2{\cal V}(Qy_H)\) for fixed \(c>0\).

Test (1) against \(Q^2 y_H\) and integrate by parts. The outer boundary term is zero. At \(r=0\) the pullback of a smooth \(U\) is smooth in \(r,\omega\), using \(\sqrt{d_i}=r\) on the minimum-axis block. If \(m_*>1\), \(W(r)\to0\) gives zero radial flux term. If \(m_*=1\), \(u(0,\omega)\) is even under reversing that coordinate and \(u_r(0,\omega)\) is odd, while each \(\Pi_n\) commutes with the reflection; their tested angular pairing is zero. The test can be made first on \([\varepsilon,r_0]\) and then \(\varepsilon\downarrow0\): all derivative and angular energy terms are integrable by the physical energy identity, because \(Q^2\) and the angular projections are bounded for fixed \(J\) and commute with radial differentiation and each \(L_{ij}\). The cutoff \(G\) vanishes near the inner end.

The radial and \(B\)-pairings with \(y_L\) vanish by orthogonality. Using (5) for the term containing \(y_H\), and then for \(G+y_L\), gives
\[
 \begin{split}
 {\cal E}(Qy_H)\ \le\ 
 &|\zeta|^2D_S{\cal V}(Qy_H)
   +{\cal E}(QG)^{1/2}{\cal E}(Qy_H)^{1/2}\\
 &+|\zeta|^2D_S\bigl({\cal V}(QG)^{1/2}
                     +e^{S N_*}\|y\|_{L^2(W\,dr\,d\omega)}\bigr)
                         {\cal V}(Qy_H)^{1/2}.                     \tag{6}
 \end{split}
\]
Here \(V\le1\) gives the low-mode estimate. On the support of \(G\) the angular coefficients of \(B\) are bounded, so (3) bounds \({\cal E}(QG)^{1/2}+{\cal V}(QG)^{1/2}\) uniformly in \(J\). Choose \(N_*=\lceil C_S M\rceil\) with \(C_S\) large enough to absorb the first term into half the left side. Equations (4), (6) and \({\cal V}(Qy_H)^{1/2}\le c^{-1/2}N_*^{-1}{\cal E}(Qy_H)^{1/2}\) give a bound for the energy norm and weighted mass by \(C_S e^{C_S M}(\|U\|_{H^1(E)}+\|P\|_{L_S})\). The low modes of \(y\) have weights at most \(e^{S N_*}\); their unweighted derivative and mass are controlled by the physical energy and (4). These assertions also hold when the energy is zero, without division.

On a fixed collar \(I=[r_1,r_0]\), \(W,V\) are bounded above and below by positive constants. Let \(J\to\infty\) in the preceding estimates to bound \(\sum_n e^{2Sn}\|u_n\|_{H^1(I;L^2(S^{p-1}))}^2\), \(u_n=\Pi_n u\), with the square of the stated right side. On this collar \(W'/W\) is bounded and \(\|B|_n\|\le C(1+n)^2\) since the sum of the rotation squares is the sphere Laplacian. Equation (1) gives \(u_n''=-(W'/W)u_n'+B u_n-\zeta^2\Pi_n(Vu)\). Use the same estimate with \(S+1\) to absorb \((1+n)^2\), and the band property and \(\|V\|_\infty\le1\) for the final term. The ordinary interval trace inequality then yields, after changing constants,
\[
 \left(\sum_n e^{2Sn}
   (\|u_n(r_0)\|_2^2+\|u_n'(r_0)\|_2^2)\right)^{1/2}
 \le C_S e^{C_S M}(\|U\|_{H^1(E)}+\|P\|_{L_S}).                  \tag{7}
\]
All exponents \(S\) are allowed, with their own fixed compact \(L_S\).

## 3. Exterior Helmholtz continuation with linear frequency cost

Fix \(T>r_0\). The coefficients of (1) are regular on \([r_0,T]\), with \(W'/W\) bounded, \(\|B|_n\|\le C_T(n+1)^2\), and \(0<V\le1\). Solve the equation first for the finite angular degrees \(0\le n\le J\), projecting the multiplication term onto those degrees and taking the matching projections of the Cauchy data (7). For the first-order variable \(v_n=((n+M)u_n,u_n')\), the diagonal radial system omitting the \(V\) term has operator norm at most \(C_T(n+M)\). The remaining blocks have \(|m-n|\le2\) and operator norm at most \(|\zeta|^2/(m+M)\le M\).

Choose \(\sigma(r)=\sigma_0-C_T(r-r_0)\), with \(C_T\) as large as this diagonal constant and \(\sigma(T)\ge3\). On differentiating \(\sum_{n\le J}e^{2\sigma(r)n}\|v_n\|_2^2\), the derivative of the weights cancels the diagonal \(2C_T n\) contribution. The band term has weighted norm at most \(3M e^{2\sigma_0}\). Thus the derivative of this sum is bounded above by \(C_{T,\sigma_0}M\) times the sum. Gronwall and (7) at \(S=\sigma_0+1\) give uniform bounds for all \(J\).

For each fixed finite set of modes, the equation gives equicontinuity of the variables and their first derivatives; extract convergent subsequences and use the uniform exponential tails for convergence of the series in smaller weighted norms, uniformly in \(r\). The equation gives the same convergence for \(u_n''\) after another smaller weight. Sphere Sobolev estimates on each eigenspace give polynomial costs in \(n\) for every fixed angular derivative. The limiting function is consequently \(C^2\) in the confocal exterior collar, satisfies (1), and has both Cauchy traces of \(U\) at \(r_0\). In physical coordinates these traces give matching value and normal derivative since the chart is orthogonal and regular at \(r_0\); the glued function solves the Helmholtz equation distributionally, hence is smooth and analytic. By analytic uniqueness from the interior these constructions for all \(T\) are compatible and all subsequences give the same extension. The uniform estimates, sphere Sobolev embedding in the exterior and inner collar, and the interior estimates used for (4) give for each \(A<\infty\)
\[
 \sup_{|x|\le A}|\widetilde U(x)|
   \le C_A e^{C_A(1+|\zeta|)}
             \bigl(\|U\|_{H^1(E)}+\|P\|_{L_A}\bigr).                \tag{8}
\]
This is a real-space compact estimate; holomorphic continuation of a full harmonic function to complex space will be used only after summation. The same proof gives uniform equicontinuity on real compacts of these extensions when the right sides and frequencies stay bounded, by the smaller-weight derivative estimates and interior regularity.

## 4. Contour summation for arbitrary entire data

Let \(D=-\Delta_E\) be the Dirichlet Laplacian with eigenvalues \(\gamma_j^2>0\), repeated by multiplicity. There are \(O_E(K^p)\) eigenfrequencies \(\gamma_j\le3K\) for \(K\ge1\): compare by domain monotonicity with a containing cube and count its explicit eigenvalues. Hence select a radius \(R_K\in[K,2K]\) at distance \(\ge c_E K^{1-p}\) from every \(\gamma_j\), by deleting intervals of that radius and choosing the constant sufficiently small. On the entire circle \(|\zeta|=R_K\),
\[
 |\gamma_j^2-\zeta^2|\ge |\gamma_j^2-R_K^2|
             \ge c_E K^{2-p}\quad\text{for all }j.                  \tag{9}
\]
For fixed entire \(P\), define the unique smooth Helmholtz solution in \(E\) with that wall trace by \(U_\zeta=P+(D-\zeta^2)^{-1}(\Delta P+\zeta^2 P)\), where the resolvent term has zero trace. Equation (9) gives a polynomial bound in \(K\) for its \(H^1(E)\) norm times \(\|P\|_{L}\) for a fixed sufficiently large complex \(L\). Explicitly the \(L^2\) norm follows from (9), and for the resolvent term \(v\), \(\|\nabla v\|_2^2\le|\zeta|^2\|v\|_2^2+\|\Delta P+\zeta^2P\|_2\|v\|_2\). Bounds for the derivatives of \(P\) use Cauchy on a larger ball. Thus (8) bounds \(\widetilde U_\zeta\) by \(C_A e^{C_A K}\|P\|_{L_A}\), uniformly all around the circle. The extension is continuous in \(\zeta\) there, locally uniformly in real \(x\): the resolvent gives interior \(H^1\) continuity, while the uniform compact bounds and equicontinuity in §3 give subsequential compact convergence; every limit is a Helmholtz solution of the limiting parameter agreeing on \(E\), so uniqueness identifies it. Holomorphic dependence of the exterior on \(\zeta\) is not needed.

Write \(F(x,z)=\sum_{k\ge0}P_k(x)z^k\). For \(K=k+1\) use the preceding construction with \(P=P_k\), and define on real space
\[
 H_k(x,z)=\frac{k!}{2\pi i}\int_{|\zeta|=R_{k+1}}
       \frac{\widetilde U_\zeta(x)e^{z\zeta}}{\zeta^{k+1}}\,d\zeta .
\]
The integrand is harmonic in \((x,z)\) for each point of the contour; compact uniform bounds and the mean-value property justify integration. On the wall \(\widetilde U_\zeta=P_k\), and Cauchy coefficient extraction gives \(H_k(x,z)=P_k(x)z^k\) there. For \(|x|,|z|\le A\), the bound in (8)–(9), \(k!R_{k+1}^{-k}\le1\), and \(R_{k+1}\le2(k+1)\) give
\[
   \sup|H_k|\le C_A e^{C_A(k+1)}\,\|P_k\|_{L_A}.
\]
For every \(\rho>0\), scalar Cauchy gives \(\|P_k\|_{L_A}\le \rho^{-k}\sup_{\|x\|\le L_A,\, |z|\le\rho}|F(x,z)|\). Therefore \(\sum_k H_k\) converges locally uniformly on all real space and is harmonic, with trace \(F\). Any harmonic function on all of \(\mathbb R^{p+1}\) has a holomorphic entire extension: its homogeneous harmonic expansion from an arbitrarily large real ball converges on any prescribed smaller complex ball, by the sphere \(L^2\) coefficient bound and real multilinear polarization (which costs at most an exponential in each degree). The same estimates give compact-open continuity in the complex topology. Choices of circles are fixed independently of \(F\), and \(U_\zeta\) is uniquely prescribed by \(P_k|_{\partial E}\); hence the lifting is linear and trace-dependent. If \(F\) is real on the real slice, take the conjugation-symmetric lifting.

## 5. All solutions, including the homogeneous case

For self-containedness the same estimate already proves the homogeneous **infinite-height** uniqueness of continuation. Let \(\phi_j\) be an orthonormal transverse Dirichlet eigenbasis of frequency \(\gamma_j\). With \(P=0\), (8) gives extensions of \(\phi_j\) satisfying \(\sup_{|x|\le A}|\widetilde\phi_j(x)|\le C_A e^{C_A(1+\gamma_j)}(1+\gamma_j)\). If \(h\) is any homogeneous-wall classical harmonic solution on \(E\times\mathbb R\), its coefficients \(h_j(z)=\langle h(\cdot,z),\phi_j\rangle\) satisfy \(h_j''=\gamma_j^2 h_j\) by usual local Dirichlet boundary regularity and integration by parts. For \(z\) in a compact interval and any \(\delta>0\),
\[
 h_j(z)=\frac{h_j(z-\delta)+h_j(z+\delta)}{2\cosh(\delta\gamma_j)},
 \qquad |h_j(z)|\le C_{\delta,I}e^{-\delta\gamma_j}.
\]
Choose \(\delta\) larger than the transverse compact growth exponent in (8); the cube eigenfrequency count in §4 gives local uniform convergence of \(\sum_j h_j(z)\widetilde\phi_j(x)\) in the whole real space. Its terms are harmonic and it agrees inside by the eigenbasis expansion. Subtract the constructed \(H\) from a nonzero-data solution to obtain the assertion for every solution. The separate finite-height homogeneous continuation proof has the stronger real-frequency growth control needed when \(\delta\) cannot be chosen large; it is not required for the theorem here.