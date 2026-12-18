# The sharp simultaneous first Steklov bound on smooth Euclidean planar domains

For a smooth bounded connected domain \(\Omega\subset\mathbb R^2\), let \(E_1(\Omega)\) be its real eigenspace for the first positive **unweighted** Steklov eigenvalue and put
\[
 \mathfrak b(\Omega)=\min_{x\in\overline\Omega}\;
 \max\{|u(x)|:u\in E_1(\Omega),\
                \|u\|_{L^2(ds/|\partial\Omega|)}=1\}.
\]
The same value is obtained by taking the infimum over interior points. This is invariant under dilation; on a domain of perimeter one, the norm is the ordinary boundary \(L^2\)-norm.

**Theorem.** Every such domain has \(\mathfrak b(\Omega)<\sqrt3\), and
\[
 \sup_{\substack{\Omega\subset\mathbb R^2\ {\rm smooth,\ bounded,\ connected}\\
                 |\partial\Omega|=1}}\mathfrak b(\Omega)=\sqrt3 .
\]
The sharp approximating domains have first positive eigenvalue of multiplicity **exactly three**. Thus the \(2^{-1/2}\) in [Jean Lagacé's Open Problem 10, April 2020, p.3](https://publish.illinois.edu/eigenvalues2020/files/2020/04/Open-problems.pdf#page=3) fails even among unit-perimeter planar domains, but the replacement \(\sqrt3\) always works there. This is separate from the unbounded result for arbitrary smooth Riemannian surfaces (of unrestricted genus) in the companion; no optimal constant for a fixed number of boundary components is asserted.

The upper bound is immediate from the multiplicity theorem of [Karpukhin–Kokarev–Polterovich, Theorem 1.1 and Corollary 1.3(i)](https://eprints.whiterose.ac.uk/id/eprint/98586/7/AIF_2014__64_6_2481_0.pdf#page=5), which gives \(m=\dim E_1\le3\). The squared norm of evaluation is the sum \(F=\sum_{i=1}^m u_i^2\) for any boundary-probability-orthonormal basis. It has boundary average \(m\). If some boundary value is below \(m\), continuity gives an interior value below \(m\); otherwise all boundary values equal \(m\) and the strict maximum principle for the nonconstant subharmonic function \(F\) gives the conclusion. Indeed \(\Delta F=2\sum_i|\nabla u_i|^2\) and the eigenfunctions are nonconstant.

The lower bound uses [Karpukhin–Stern, *From Steklov to Laplace*, Theorem 1.1 and the sphere case](https://discovery.ucl.ac.uk/id/eprint/10194581/1/FBMS_paper_v6.pdf#page=4) and the boundary-homogenisation mechanism of [Karpukhin–Lagacé, *Flexibility of Steklov eigenvalues via boundary homogenisation*, Theorems 1.1, 1.5 and §3](https://link.springer.com/article/10.1007/s40316-022-00207-8). The latter gives convergence of individual eigenvalues to a boundary-weighted problem, which does not preserve eigenvalue multiplicity. Here a five-parameter transversality argument makes the whole three-dimensional cluster a single eigenvalue after smooth corrugation, and a separate uniform boundary estimate controls evaluations.

## 1. A weighted planar model with large evaluation at every point

Take the orientable genus-zero, embedded free-boundary minimal surfaces \(\Sigma_k\subset\overline{B^3}\) with \(k\) boundary circles given by Karpukhin–Stern in the sphere case of Theorem 1.1. They come from maximizing the first normalized Steklov eigenvalue, are induced by first Steklov coordinate eigenfunctions, and their supports tend to \(S^2\) in Hausdorff distance; their boundary length measures converge to \(2\,dA_{S^2}\). These statements refer to the surfaces as embedded, with the intrinsic induced metric and ordinary boundary arclength. In particular \(\inf_{\Sigma_k}|x|\to1\), while the matrix of the three coordinate functions in the boundary probability inner product is
\[
 G_k=\frac{\int_{\partial\Sigma_k}xx^{\mathsf T}\,ds}{|\partial\Sigma_k|}
 \longrightarrow \frac13 I_3 .
 \tag{1}
\]
For large \(k\) the coordinates are linearly independent and, by the same genus-zero multiplicity bound, are the entire first eigenspace. Their evaluation norm is \(\sqrt{x^{\mathsf T}G_k^{-1}x}\); it tends to \(\sqrt3\) uniformly on \(\Sigma_k\).

Fix one sufficiently large \(k\ge3\) for now. By circle-domain uniformization take a bounded smooth planar circle domain \(D\) conformally diffeomorphic to \(\Sigma_k\). The diffeomorphism is smooth with nonvanishing differential up to each boundary component: in smooth isothermal boundary charts on \(\Sigma_k\) the boundary is straight, and the conformal map and its inverse extend locally by reflection from the circle boundary charts of \(D\). The continuous circle-to-circle boundary correspondence here is the usual prime-end boundary correspondence for finitely many smooth Jordan boundaries. Equivalently one can use the smooth case of the uniformization step in [Karpukhin–Lagacé, proof of Theorem 1.1](https://link.springer.com/article/10.1007/s40316-022-00207-8#Sec5). In dimension 2 the Dirichlet energy is unchanged. The induced boundary length is \(\rho\,ds\) on \(\partial D\), where \(\rho>0\) is smooth. Thus this is the generalized Steklov form with numerator \(a(u,v)=\int_D\nabla u\cdot\nabla v\), boundary form \(\int_{\partial D}\rho uv\), and first positive eigenspace of dimension three. Its evaluations with the boundary probability norm reproduce (1).

## 2. A trace-free derivative that is onto

Fix a large constant \(M\) with \(M\rho>1\) everywhere (multiplying a boundary weight by \(M\) does not change the eigenspaces or the boundary probability inner product). Denote its unnormalized boundary form by \(B_0(u,v)=\int_{\partial D}M\rho uv\), its first positive eigenvalue by \(\lambda>0\), and a \(B_0\)-orthonormal basis of the first eigenspace by \(f_1,f_2,f_3\). As functions on \(\Sigma_k\) these are the three coordinates multiplied by some fixed invertible matrix.

The linear mapping
\[
 w\longmapsto \Big(\int_{\partial D}w f_i f_j\,ds\Big)_{i,j=1}^3^{\,0}
 \quad(C^\infty(\partial D,\mathbb R)\longrightarrow {\rm Sym}_0(3))
 \tag{2}
\]
is onto, where superscript \(0\) denotes subtraction of a scalar matrix to make the trace zero. Otherwise some nonzero symmetric traceless matrix annihilates it, so the associated quadratic form in \((f_1,f_2,f_3)\) vanishes pointwise on \(\partial D\). By the invertible coordinate change this would put all \(k\) pairwise disjoint embedded boundary circles of \(\Sigma_k\subset B^3\) in the zero set on \(S^2\) of one nonzero real homogeneous quadratic. That zero set cannot contain three disjoint circles. For a nonsingular indefinite quadratic the two parts distinguished by the sign of the unique one-dimensional sign eigencoordinate are exactly two closed smooth curves (solve that coordinate in terms of the angle of the other two). For a rank-two indefinite quadratic it is two great circles meeting at two vertices, and any embedded circle in that graph passes through the vertices. Semidefinite cases give a great circle, a pair of points or the empty set. In the nonsingular case an embedded circle contained in one of the two smooth circles must be the whole circle. This proves (2).

Choose five real smooth \(w_j\) whose images form a basis in (2), and set
\[
 b_t=M\rho+\sum_{j=1}^5 t_jw_j,\qquad
 B_t(u,v)=\int_{\partial D}b_t uv\,ds,
 \qquad |t|\le r.
\]
Reduce the ball radius \(r>0\) so that \(b_t\ge1+\eta>1\) and the first three positive weighted eigenvalues, counted with multiplicity, lie in a cluster isolated from 0 and from the fourth. For each \(t\) take the \(B_t\)-orthogonal projection of the boundary trace of \(f_i\) onto this cluster, realized as an element of the harmonic cluster space. This projected triple is a frame for all sufficiently small \(r\), because at zero it is a basis. Make it \(B_t\)-orthonormal with the positive inverse square root of its Gram matrix, and write \(H(t)\) for its real symmetric Dirichlet energy matrix.

For justification of the differentiable chart: on the fixed \(H^1(D)\) Hilbert space with inner product \(a+B_0\), the operator associated with \(B_t\) is compact, and the operator associated with \(a+B_t\) is positive invertible. The product obtained by sandwiching the first operator by the inverse positive square root of the second is compact self-adjoint and analytic near zero; its nonzero eigenvalues are \((1+\lambda_j(t))^{-1}\). Its isolated Riesz projection and therefore the trace-cluster frame and its Gram inverse square root are analytic near zero. At \(t=0\), \(H(0)=\lambda I\). Differentiating in this frame gives
\[
 dH(0)_{ij}=-\lambda\, dB_0(f_i,f_j),
 \tag{3}
\]
since on the first eigenspace \(a(f_i,v)=\lambda B_0(f_i,v)\) for every \(v\in H^1(D)\), and the frame derivative terms then cancel by differentiating its boundary orthonormality. Consequently \(F(t)=H(t)^0\) is a local diffeomorphism from \(\mathbb R^5\) to \({\rm Sym}_0(3)\) at zero. Shrinking \(r\) again, its only zero in the closed parameter ball is \(0\) and its degree at zero is \(+1\) or \(-1\).

## 3. Smooth Euclidean realization of the family and an exact triple

Parametrize each boundary circle by arclength \(\gamma(s)\), \(s\in\mathbb R/\ell\mathbb Z\), with outward unit normal \(\nu(s)\). Let \(A_t(s)>0\) be the unique solution of
\[
 \frac1{2\pi}\int_0^{2\pi}\sqrt{1+A_t(s)^2\cos^2 u}\,du = b_t(s).
\]
The function of \(A\) is smooth with positive derivative for \(A>0\), rises from 1 to infinity, and the weights stay in a compact subset of \((1,\infty)\), so \(A_t\) is smooth and bounded with bounded arclength derivatives uniformly over the parameter ball. Replace each boundary circle by the smooth normal graph with height
\[
 h_{n,t}(s)=\frac{\ell}{2\pi n}A_t(s)\sin(2\pi ns/\ell).
\]
These graphs are disjoint for large \(n\), and bound a connected domain \(D_{n,t}\) diffeomorphic to \(D\). More precisely, extend the boundary map to a diffeomorphism \(\Phi_{n,t}:D\to D_{n,t}\): in fixed tubular coordinates \((s,v)\), replace \(v\) by \(v+\chi(nv/T)h_{n,t}(s)\), with \(\chi\) smooth, compactly supported, equal to 1 near 0, and \(T\) a fixed sufficiently large constant. The derivative in \(v\) is at least \(1/2\) by the uniform \(O(1/n)\) height; the arclength derivative is uniformly bounded; outside these collars it is the identity. Thus the maps and their inverses have uniform Lipschitz constants, and each is smooth.

Pull back the **unweighted** forms from \(D_{n,t}\):
\[
 a_{n,t}(u,v)=\int_D A_{n,t}\nabla u\cdot\nabla v,\qquad
 B_{n,t}(u,v)=\int_{\partial D}b_{n,t}uv\,ds.
\]
The matrices \(A_{n,t}\) are uniformly bounded and uniformly elliptic, and equal \(I\) except on collars of area \(O(1/n)\). On every circle the boundary weight equals
\[
 b_{n,t}(s)=\sqrt{1+A_t(s)^2\cos^2(2\pi ns/\ell)}+O(1/n)
\]
uniformly, by differentiating the normal graph and using its \(O(1/n)\) height. It is uniformly bounded above and below. For every sequence \(t_n\to t\), \(b_{n,t_n}\rightharpoonup^* b_t\) in \(L^\infty(\partial D)\): first test against continuous functions and average over each full period cell, using uniform continuity of the test and of \(A_t\); then approximate an \(L^1\) test using the uniform \(L^\infty\) bound.

Here are the spectral compactness details needed for the degree argument. Along any such sequence \(t_n\to t\), upper bounds for each eigenvalue follow by min–max on the fixed limiting finite-dimensional test span, since \(a_{n,t_n}\to a\) on fixed functions and \(B_{n,t_n}\to B_t\) there. Normalize any finite number of low eigenfunctions \(v_j^{(n)}\) in the pulled-back boundary norm. Their \(H^1(D)\) norms are uniformly bounded by ellipticity, \(B_{n,t_n}\ge c\|\mathrm{tr}(\cdot)\|_2^2\), and the fixed Poincaré inequality with a boundary norm. Subsequence limits are weak in \(H^1(D)\), strong in \(L^2(D)\), and strong in boundary \(L^2\) by the compact trace. The limit weak eigen-equation follows by testing against any fixed \(w\in H^1(D)\). For the additional gradient integral on the collar use the bound \(C\|\nabla v_j^{(n)}\|_2\|\nabla w\|_{L^2(\mathrm{collar})}=o(1)\); on the boundary use the strong trace and the weak-* weight limit. The limiting eigenfunctions remain \(B_t\)-orthonormal. The ordered eigenvalues therefore converge by the lower bound from min–max on the limiting orthonormal span. In fact the convergence of these eigenfunctions is strong in \(H^1(D)\): in \(a_{n,t_n}(v_j^{(n)}-v_j,v_j^{(n)}-v_j)\), both diagonal terms and the cross term converge to the same limiting energy.

For each large \(n\), project the same fixed \(f_i\) into the first-three positive eigenvalue cluster using \(B_{n,t}\) and orthonormalize as before. The energy matrix \(H_n(t)\) converges uniformly on \(|t|\le r\) to \(H(t)\). Indeed for any \(t_n\to t\) use the preceding compactness simultaneously for the three cluster eigenfunctions. The Gram and pre-orthonormalization energy matrices have entries \(\sum_j d_{ij}d_{i'j}\) and \(\sum_j\lambda_jd_{ij}d_{i'j}\), respectively, where \(d_{ij}=B_{n,t_n}(f_i,v_j^{(n)})\). Thus their limits are the analogous basis-independent cluster matrices at \(t\). The limiting Gram is uniformly positive definite on the closed small ball, justifying the frame and its inverse square root for all large \(n\). Fixed-\(n\) continuity follows by the same argument with coefficients continuous in \(L^\infty\) at fixed \(n\); there is a uniform spectral separation from zero and the fourth eigenvalue. Sequential convergence on the compact parameter ball proves uniform convergence.

It follows that \(F_n(t)=H_n(t)^0\) has a zero \(t_n\) in \(|t|<r\): the straight-line homotopy from \(F_n\) to \(F\) has no boundary zero for large \(n\), and \(F\) has nonzero degree. Any such sequence of zeros has \(t_n\to0\) by uniform convergence and uniqueness of the zero of \(F\) in the closed ball. At \(t_n\) the real symmetric energy matrix on the orthonormalized three-dimensional cluster is scalar. Thus the first positive eigenvalue of the actual Euclidean domain \(D_{n,t_n}\) has multiplicity **exactly three**; its nearby eigenvalues do not merely approach each other.

## 4. Uniform evaluation, including at every oscillating boundary point

The preceding pullback convergence improves to uniform convergence on \(\overline D\) for any convergent sequence of low eigenfunctions just used. Here one cannot invoke a high-regularity boundary estimate on the corrugated domains, whose curvatures need not stay bounded. Instead use fixed smoothly flattened charts on \(D\) and their pulled-back divergence forms, still with uniform boundedness and ellipticity. In a chart with inward coordinate \(y>0\), the weak conormal boundary equation has right-hand side
\(\int_{y=0}g_n(s)\varphi(s,0)\,ds\), where \(g_n\) is the pulled-back weight times the eigenvalue and the trace, with the fixed chart Jacobian. For any finite \(q\), \(\|g_n\|_{L^q}\le C_q\), since \(H^1(D)\) traces lie in \(H^{1/2}(\partial D)\subset L^q(\partial D)\) in dimension one and the weights/eigenvalues are uniformly bounded.

Extend the solution evenly across \(y=0\), and reflect the coefficient matrix by conjugation with \(\mathrm{diag}(1,-1)\) on \(y<0\). The reflected equation has right-hand side \(2\int g_n(s)\varphi(s,0)\,ds\) in weak form. This is exactly \(\int V_n\cdot\nabla\varphi\) with \(V_n=-\mathrm{sgn}(y)g_n(s)e_y\) on the doubled chart, for compactly supported test functions there. In particular the reflected coefficient is uniformly elliptic and bounded, and \(V_n\) is uniformly \(L^q\) for some \(q>2\). The standard interior divergence-form Hölder estimate with such data (Gilbarg–Trudinger, *Elliptic Partial Differential Equations of Second Order*, Theorem 8.24) gives a common Hölder modulus on smaller charts; apply the homogeneous version in the interior. A fixed finite cover of the closure and the uniform \(L^2\) bound therefore give compactness in \(C^0(\overline D)\). Every uniform limit is the already identified weak limit. This applies to any choice of a boundary-orthonormal triple of eigenfunctions at the degree zeros, after passing to subsequences, and hence to the projected orthonormal frames themselves.

Finally \(\Phi_{n,t_n}\) identifies the actual evaluation points of \(\overline{D_{n,t_n}}\) with every point of \(\overline D\), without omitting boundaries. If \(e_i^{(n)}\) denote the pulled-back \(B_{n,t_n}\)-orthonormal frame of the first eigenspace, its boundary-probability evaluation norm squared at that point is
\[
 B_{n,t_n}(1,1)\sum_{i=1}^3 |e_i^{(n)}(x)|^2 .
\]
The analogous expression converges uniformly to the model's evaluation norm squared, by the uniform frame convergence and \(B_{n,t_n}(1,1)\to B_0(1,1)\). Thus the minima converge to \(\mathfrak b(\Sigma_k)\). Now let \(k\to\infty\) in (1), choosing the corrugation sufficiently fine separately for each \(k\). Rescaling each resulting smooth Euclidean domain to perimeter one leaves \(\mathfrak b\) unchanged. This proves the sharp lower bound.
