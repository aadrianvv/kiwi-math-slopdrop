# Global convergence of the normalized intersection-body iteration on symmetric convex bodies

Research proof, 18 December 2026. Not externally refereed.

**Theorem.** Let \(n\ge3\), and let \(K\) be an origin-symmetric convex body in \(\mathbb R^n\). Let \(B\) be the unit ball and \(J K=(|B|/|I K|)^{1/n}I K\), where \(I K\) is the classical intersection body. There is one origin-centered ellipsoid \(E\) of volume \(|B|\) such that
\[
J^{2j}K\longrightarrow E,\qquad J^{2j+1}K\longrightarrow E^\circ
\]
in the original coordinates, in the uniform radial metric. In particular the global attraction is stronger than convergence of the linear equivalence class. Write \(E=AB\), \(\det A=1\), and use the fixed \(A\) to put the even limit at \(B\). With
\[
\lambda_4=\frac{9}{(n+1)^2},\qquad \lambda_6=\frac{225}{(n+1)^2(n+3)^2},
\]
there is a spherical harmonic \(Y\) of degree four (possibly zero) such that
\[
\rho_{A^{-1}J^{2j}K}=1+\lambda_4^jY+O_K(\lambda_6^j)\quad\text{in }C^0(S^{n-1}).
\tag{1}
\]
Nonzero \(Y\) occurs even for strictly convex smooth examples arbitrarily close to \(B\). The odd subsequence has the same error rate, with \(A^{-1}\) replaced by \(A^T\) and \(Y\) replaced by \(3Y/(n+1)\). The scope is symmetric convex input, not all star bodies.

**Provenance.** [Zvavitch, 2010 Marne workshop, slides 43–45](https://djalil.chafai.net/archives/marne2010workshop/talks/Zvavitch.pdf#page=43) asks whether the iterated Banach–Mazur distance to a ball tends to one globally and discusses the convex case. The present theorem answers that case; it does not assert strict one-step monotonicity of Banach–Mazur distance.  [Fish–Nazarov–Ryabogin–Zvavitch, Adv. Math. 2011, Theorem 1 and Remark 1](https://www.math.kent.edu/~ryabogin/fishball.pdf#page=2) prove local convergence in Banach–Mazur distance, even for star bodies. [Milman–Shabelman–Yehudayoff, Invent. Math. 2025, Theorem 1.1](https://link.springer.com/article/10.1007/s00222-025-01342-z) classify all (positive-dilation) two-cycles. [Spektor, arXiv:2607.09412v1, Theorem 1.4 and Corollary 1.5](https://arxiv.org/html/2607.09412v1) gives local quantitative stability and normal attraction in a Sobolev neighborhood, including the sharp transverse linear eigenvalue. [Lin–Tang, arXiv:2611.23812v2, §§1.2, 8](https://arxiv.org/html/2611.23812v2) develop the strict nonlinear-power Lyapunov comparison and the full finite-period classification for a more general family whose critical hyperplane endpoint is \(I^2\). Neither their finite-period classification nor the local results are claimed anew. The added assertion here is the global normalized dynamics on symmetric convex bodies, including its actual limit in fixed coordinates and leading-mode asymptotic. Targeted searches for global convergence, fixed-coordinate iteration, and the cited manuscripts did not find that assertion. This does not address translated homothety in the literal wording of Gardner 8.6.

## 1. Strict Lyapunov comparison and global entry into the local regime

Let \(R\) be the probability Funk transform: average over the equatorial sphere \(\{v:v\cdot u=0\}\). It is self-adjoint for the probability spherical surface measure \(\sigma\), by symmetry of the Haar-distributed orthogonal pair. We have \(\rho_{I K}=\kappa_{n-1}R(\rho_K^{n-1})\), where \(\kappa_m\) is the volume of the \(m\)-dimensional unit ball. Use the norm \(\|r\|_n\) for volume normalization; \(|K|=|B|\|r\|_n^n\).

With \(q=n,\ p=n/(n-1)\) and \(f=r^{n-1}/\|r\|_n^{n-1}\), the normalized step on the \(L^p\) unit positive function is
\[
Tf=\left(\frac{Rf}{\|Rf\|_q}\right)^{q-1}.
\]
Writing \(\ell(K)=\|Rf\|_q\), the simple self-adjoint form of the power-method comparison is
\[
\|Rf\|_q=\langle Tf,Rf\rangle=\langle RTf,f\rangle\le\|RTf\|_q.
\tag{2}
\]
Equality is exactly the unique norming condition \(T^2f=f\) by strict Hölder equality for \(1<p,q<\infty\). Hence \(\ell(JK)\ge\ell(K)\), with equality precisely when \(I^2K\) is a positive dilate of \(K\), equivalently when \(K\) is a centered ellipsoid by Milman–Shabelman–Yehudayoff. Further,
\[
I(AK)=|\det A|\,A^{-T}(IK),\qquad
\ell(K)^n=\frac{\kappa_n^{\,n-2}}{\kappa_{n-1}^{\,n}}\frac{|IK|}{|K|^{n-1}}
\tag{3}
\]
for invertible \(A\). Indeed the section volume change on a hyperplane of unit normal \(v\) under \(A\) is \(|\det A|\,|A^{-T}v|\), yielding the radial identity, and the volume formula yields the second equality. It follows that \(\ell\) is invariant under all invertible linear coordinate changes, and \(J(AK)=A^{-T}J(K)\), \(J^2(AK)=A J^2(K)\) for \(\det A=1\).

Busemann's convexity theorem for central sections makes all iterates convex (see Fish et al., Remark 1 for this exact use). For the shape of each iterate, send its John ellipsoid to \(B\); all representatives belong to the compact family \(B\subset Q\subset\sqrt n B\) of symmetric convex bodies. Hausdorff and uniform radial convergence agree there because of the common inscribed ball and uniform radial bounds. On that compact family \(R\), positive radial powers and positive normalization give continuity of each fixed iterate, of \(\ell\), and of \(\Delta(Q)=\ell(JQ)-\ell(Q)\). In particular \(\ell\) is bounded along the entire orbit. By monotonicity \(\Delta(J^{2j}K)\to0\). Every limit of John representatives of those even iterates therefore has \(\Delta=0\), and is an ellipsoid. This proves convergence in Banach–Mazur distance to \(B\). More specifically, for any fixed uniform-radial neighborhood of \(B\) there is an even iterate whose volume-normalized representative enters it using a determinant-one linear change: choose an ellipsoidal limit \(Q_*\) of the John representatives, apply one fixed change sending \(Q_*\) to \(B\) to that subsequence, and normalize volumes. The composed map on the volume-normalized input and output then has determinant one, choosing the John maps orientation-preserving. The analogous entry bound is uniform in shape: the compact complement of any such open ellipsoid neighborhood has a positive minimum of \(\Delta\), so bounded increase permits only a bounded number of even indices there.

## 2. Convergence in fixed coordinates near the ball

Work on the Banach space \(C^0_{\rm even}(S^{n-1})\). On the open positive cone \(R\), powers and the positive norm \(\|r\|_n\) make \(J\) a smooth Banach-space map. Use a volume chart \(r=\varphi(f)=(1+f)/\|1+f\|_n\) for even mean-zero small \(f\); its inverse is \(f=r/\int r\,d\sigma-1\). Its derivative at zero is the identity on the mean-zero space. The chart derivative of \(G=J^2\) at zero is \((n-1)^2 R^2\), since that of \(J\) is \((n-1)R\).

Let \(V_2\) be the degree-two spherical harmonics and \(\Pi_2\) their \(L^2\)-orthogonal projection (bounded on \(C^0\)). Of the volume-\(|B|\) ellipsoids, those near \(B\) form a smooth chart graph \(f=y+h(y)\), where \(y=\Pi_2f\in V_2\), \(h(y)\) has zero degree two and zero mean, \(h(0)=Dh(0)=0\). Indeed \(E=\exp(Q)B\) for a small symmetric trace-free \(Q\), and its radial derivative at zero is \(u\cdot Q u\), an isomorphism onto \(V_2\); apply the finite-dimensional inverse function theorem to the projection. By (3), every point of this graph is fixed by \(G\). Write the coordinates off the graph as \(f=y+h(y)+w\).

On the transverse space \(W=\{w:\Pi_2w=\int w=0\}\) the linearized map is \(L=(n-1)^2R^2\). The even Funk multiplier in degree \(2k\) is
\[
(-1)^k\prod_{a=0}^{k-1}\frac{2a+1}{n-1+2a};
\tag{4}
\]
see Fish et al., §2. Its absolute value decreases and is \(O((1+k)^{-(n-2)/2})\). Thus \(L^m:L^2\to H^{m(n-2)}\) boundedly; taking \(m\) with \(m(n-2)>(n-1)/2\) gives \(L^m:L^2\to C^0\). Combining with the \(L^2\) spectral bound on \(W\), and treating finitely many small powers by \(C^0\) boundedness, gives \(\|L^j\|_{W\to W}\le C\lambda_4^j\) in the uniform norm. (For \(n=3\), \(m=2\) powers of \(L\), i.e. four of \(R\), suffice.) The identical argument on degrees at least six gives the bound \(C\lambda_6^j\). In particular the norm
\[
\|w\|_*=\sup_{j\ge0}\lambda_4^{-j}\|L^jw\|_\infty
\tag{5}
\]
is equivalent to \(\|\cdot\|_\infty\) on \(W\) and \(\|L\|_*\le\lambda_4\).

Fix any \(\theta\in(\lambda_4,1)\). The coordinate map \((y,w)\mapsto(y',w')\) is smooth, fixes \((y,0)\), and its transverse derivative at \((0,0)\) is \(L\). Hence on a sufficiently small rectangular neighborhood, integration of the derivative along the segment from \((y,0)\) to \((y,w)\) yields uniformly
\[
\|w'\|_*\le\theta\|w\|_*,\qquad |y'-y|\le C\|w\|_* .
\tag{6}
\]
Starting in a smaller rectangle ensures forever remaining in the first: sum the bound \(C\theta^j\|w_0\|_*\), with the initial rectangle chosen to have enough margin. Thus \(w_j\to0\), \(y_j\to y_\infty\), and the actual radial functions converge to the ellipsoid chart point \(y_\infty+h(y_\infty)\), at rate \(O(\theta^j\|w_0\|_*)\). Apply this to the even iterate entering the local neighborhood in §1. Covariance of \(G\) uses the *same* determinant-one change throughout the subsequent even orbit, so undoing that one change gives convergence in the original coordinates. The odd limit is \(JE=E^\circ\), since \(E=AB\) with \(\det A=1\) and \(J(B)=B\).

## 3. Exact leading transverse mode and its attainment

Change coordinates once more by a fixed determinant-one map so the *limit* \(E\) is \(B\). In these coordinates \(y_j,w_j=O(\theta^j)\) for any fixed \(\theta>\lambda_4\), by §2 and smooth coordinate changes acting boundedly on radial functions. Choose \(\theta\) so that \(\theta^2<\lambda_6\), possible since \(\lambda_4^2<\lambda_6<\lambda_4\) for \(n\ge3\). At zero the cross derivative \(D_w y'\) vanishes, and \(D_w w'=L\). Smoothness, and \(G(y,0)=(y,0)\), therefore give
\[
|y_{j+1}-y_j|=O(\theta^{2j}),\qquad
w_{j+1}=Lw_j+e_j,\quad \|e_j\|_\infty=O(\theta^{2j}).
\tag{7}
\]
Since \(y_\infty=0\), sum the first bound backwards to get \(y_j=O(\theta^{2j})\). The degree-four component of \(\lambda_4^{-j}w_j\) converges to \(Y\), because the increments \(\lambda_4^{-j-1}\Pi_4e_j\) form a convergent series, with unnormalized tail \(O(\theta^{2j})\). The components of degree at least six are \(O(\lambda_6^j)\): use variation of constants, the power bound proved after (4), and sum the geometric ratio \(\theta^2/\lambda_6<1\). Near zero \(h(y)=O(|y|^2)\) and \(\varphi(f)=1+f+O(\|f\|_\infty^2)\), proving (1). Applying the one-step Taylor formula after the fixed odd coordinate change \(A^T\) gives the stated odd expansion, since the one-step multiplier on degree four is \(3/(n+1)\).

For attainment take \(r_0=\varphi(\varepsilon Y_4)\) with a fixed nonzero real harmonic \(Y_4\) of degree four. For small \(\varepsilon\), its radial graph is smooth and positively curved. Here \(y_0=0\), and the stronger center increment estimate \(|y'-y|\le C(|y|+\|w\|_*)\|w\|_*\), together with (6), gives \(\sup_j|y_j|=O(\varepsilon^2)\): iterate \( |y'|\le (1+C\|w\|_*)|y|+C\|w\|_*^2\) and use the summable geometric bounds. The change sending the limiting ellipsoid to \(B\) is then \(I+O(\varepsilon^2)\); after this change \(w_0=\varepsilon Y_4+O(\varepsilon^2)\). All local rate bounds in the recentered coordinates are \(O(|\varepsilon|\theta^j)\) (use (6) and summing the center increments to the limit), so \(e_j=O(\varepsilon^2\theta^{2j})\). The convergent degree-four series now gives \(Y=\varepsilon Y_4+O(\varepsilon^2)\ne0\) for sufficiently small nonzero \(\varepsilon\). This shows that the leading exponential rate cannot be lowered in general.
