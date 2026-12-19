# Gumbel Hausdorff law for all positive sampling densities on a smooth convex boundary

**Theorem.** Let \(K\subset\mathbb R^{m+1}\), \(m\ge1\), have \(C^{2,\eta}\) boundary and everywhere positive Gauss curvature, where \(0<\eta\le1\). Sample \(n\) independent points on \(M=\partial K\) with any positive Hölder probability density \(h\) relative to surface area. Write \(g\) for the second fundamental form, \(dV_g=\sqrt{\kappa_K}\,dS\), \(f=h/\sqrt{\kappa_K}\), \(f_*=\min f>0\), \(r=f/f_*\), and let \(v_m\) be the Euclidean unit-ball volume. Fix \(k\ge1\). Let \(H_{n,k}\) be the largest Hausdorff error from \(K\) of the sample hull after deleting at most \(k-1\) sample points (\(k=1\) is the ordinary error). Define
\[
 c_m=\frac1{m!}\left(\frac{\sqrt\pi\,\Gamma(m/2+1)}{\Gamma((m+1)/2)}\right)^{m-1},\qquad
 I(u)=\int_M r(z)^{m+k-1} e^{-u(r(z)-1)}\,dV_g(z).
\]
For \(u_n\) the unique solution above \(m+k\), for large \(n\), of
\[
 \frac{c_m}{(k-1)!}\ n f_*\,u_n^{m+k-2} e^{-u_n}\, I(u_n)=1, \tag{1}
\]
we have
\[
 n v_m f_* (2H_{n,k})^{m/2}-u_n
 \ \Longrightarrow\ G,\qquad \Pr(G\le x)=e^{-e^{-x}}. \tag{2}
\]
The same result holds for an independent Poisson number of samples of mean \(n\). In particular no nondegeneracy, finite number, or positive-volume hypothesis on the minima of \(h/\sqrt{\kappa_K}\) is needed. The centering is \(\log n+O(\log\log n)\).

For \(h\propto\sqrt{\kappa_K}\) and \(k=1\), (1) gives \(u_n=\log n+(m-1)\log\log n+\log c_m+o(1)\), recovering [Sonnleitner, Theorem 1](https://arxiv.org/pdf/2508.16442v1#page=2) after the change of variable in (2). The explicit open extension at the end of his theorem is to the other sampling densities; his introduction assumes positive \(C^1\) densities, all covered here. The first-order law for those densities already follows from [Glasauer–Schneider (1996)](https://www.tha.de/~glasauer/publ/glasschn.pdf). [Bräker–Hsing–Bingham (1998)](https://www.cambridge.org/core/journals/advances-in-applied-probability/article/on-the-hausdorff-distance-between-a-convex-set-and-an-interior-random-convex-hull/114E2BAAC5A8FEFDC4F327BDAD7FDF3E) concern samples inside planar bodies. [Calka–Yukich's announced higher-dimensional Gumbel law](https://www.mathematics.uni-bonn.de/him/video-recordings/tp_2024_01_ws_1_video) likewise concerns the uniform **interior** model, not variable boundary sampling.

### 1. A relative small-box consequence of homogeneous covering

Use a Poisson process on \(\mathbb R^m\) of constant center intensity \(\rho\) and independent open balls of radii \(aY\), for a fixed \(0<Y\le1\) almost surely. Put
\[
 b=v_m\mathbb E Y^m,\quad D=\frac{c_m(\mathbb E Y^{m-1})^m}{(k-1)!(\mathbb E Y^m)^{m-1}},\quad
 \mu=\rho b a^m,\quad j(a,\rho)=D\,\rho\,\mu^{m+k-2}e^{-\mu}.
\]
We use the precise homogeneous result of [Janson, Theorem 1.1 and §9 (1986)](https://archive.ymsc.tsinghua.edu.cn/pacm_download/117/6382-11511_2006_Article_BF02399201.pdf), in its Poisson formulation [Penrose, Lemma 7.2 and (3.1)](https://link.springer.com/article/10.1007/s00440-022-01182-5): for a fixed compact Jordan target \(V\), if \(\rho\to\infty\) and \(\mu-\log\rho-(m+k-2)\log\log\rho\to\beta\), the probability of full \(k\)-coverage tends to \(\exp(-D|V|e^{-\beta})\). The centers range over all of \(\mathbb R^m\).

**Relative lemma.** Let \(Q=\ell A[0,1]^m\) up to translation, with \(\|A\|,\|A^{-1}\|\) uniformly bounded, and let \(Q'\) be any Borel target between its inner parallel sets with clearances \(C_1a\) and \(C_2a\), where \(C_2\ge C_1\ge1\) are fixed. Suppose \(\mu\to\infty\), \(\ell^m j(a,\rho)\to0\), and \((a/\ell)\mu^m\to0\). Then
\[
 \Pr(Q'\text{ is not fully }k\text{-covered})=(1+o(1))\,|Q|j(a,\rho). \tag{3}
\]
These hypotheses are sequential, and the conclusion is uniform over any family satisfying them uniformly.

To prove this, choose a positive integer \(N\to\infty\) so that \(N^m|Q|j\to1\), and tile \(NQ\) by \(N^m\) translated copies of \(Q\) with congruently translated targets \(Q'\). Full coverage of the targets has probability \((1-q)^{N^m}\), where \(q\) is the single-target failure probability: each only sees centers in its own tile. Rescale \(NQ\) by \((N\ell)^{-1}\). The rescaled intensity \(\rho'=\rho(N\ell)^m\) satisfies \(D\rho'\mu^{m+k-2}e^{-\mu}\,|\det A|\to1\), so \(\log\rho'\sim\mu\) and the displayed homogeneous theorem gives full coverage probability \(e^{-1}+o(1)\). For varying \(A\), pass along any subsequence to \(A\to A_0\) (compactness), and squeeze \(A[0,1]^m\) between translated dilations by \(1\pm o(1)\) of the fixed parallelepiped \(A_0[0,1]^m\); apply the theorem with fixed dilation \(1\pm\epsilon\) and then let \(\epsilon\downarrow0\).

The discrepancy between coverage of \(NQ\) and its interior targets is \(o(1)\). The removed strips have a Euclidean \(\delta\)-net of at most \(C |NQ| (a/\ell)\delta^{-m}\) points, for \(\delta=a/\mu^2\) (adjust constants to give mesh at most \(\delta\)). An uncovered point, or a point covered less than \(k\) times, forces some net point to be covered less than \(k\) times by balls of radii \((aY-\delta)_+\). Their mean coverage is at least \(\mu-O(1/\mu)\), by the Lipschitz bound on the \(m\)th power. The net probability costs at most \(C\mu^{k-1}e^{-\mu}\) per point. The union bound is \(O(|NQ|j(a,\rho)(a/\ell)\mu^m)=o(1)\), with \(j=D\mu^{m+k-1}e^{-\mu}/(b a^m)\). Hence \((1-q)^{N^m}\to e^{-1}\), giving (3). This step extracts a relative rare probability from the cited fixed-domain limit; an absolute \(o(1)\) local error alone would not suffice.

### 2. Inhomogeneous marked covering on a compact manifold

Let \(M\) be any compact \(m\)-manifold without boundary, with a uniformly positive definite metric \(g\) whose chart coefficient matrices are Hölder in a finite smooth atlas (a \(C^{1,1}\) atlas suffices), and let \(f>0\) be Hölder. Decrease \(\eta>0\) to a common exponent. Take Poisson centers of intensity \(t f\,dV_g\) and independent geodesic balls of radii \(aY\). Suppose \(a\to0\), that \(\mu_*=t f_* b a^m\to\infty\), and that
\[
 J(a,t)=\int_M j(a,t f(z))\,dV_g(z)\ \longrightarrow\ \lambda\in(0,\infty). \tag{4}
\]
Then the full \(k\)-coverage probability tends to \(e^{-\lambda}\).

Indeed \(\mu_*=m\log(1/a)+O(\log\log(1/a))\). This follows by bounding \(J\) above by \(C a^{-m}\mu_*^{m+k-1}e^{-\mu_*}\), and below by the same expression times \(c\mu_*^{-m/\eta}\): a coordinate ball of radius \(c\mu_*^{-1/\eta}\) about any minimizer has \(t f(z)b a^m\le\mu_*+C\). In particular \(\sup j=O(\mu_*^{m/\eta})\).

Take \(\ell=(\log(1/a))^{-L}\) with \(L>m+m/\eta+2\). Use finitely many relatively compact coordinate boxes whose interiors cover \(M\), assigning overlaps to the first box. The resulting chart pieces have boundaries in a fixed finite union of compact Lipschitz hypersurface pieces. In each chart retain the grid cubes of side \(\ell\) whose closures are contained in the interior of its chart piece. The omitted region is within \(C\ell\) of the fixed boundaries. Trim each retained cube by a coordinate width \(C_0a\), where \(C_0\) is chosen uniformly large enough that any point in its trimmed target can only be covered from that cube. For the omitted region including these trims, a \(g\)-metric \(\delta\)-net with \(\delta=a/\mu_*^2\) has at most \(C(\ell+a/\ell)\delta^{-m}\) points: the \(\delta\)-neighborhood has the same volume bound, from the fixed hypersurface neighborhoods and the coordinate grid-face strips. In each chart, metric and \(f\) Hölder continuity on \(O(a)\) neighborhoods show the mean at any net point for radii \((aY-\delta)_+\) is at least \(\mu_*-O(\mu_*a^\eta+1/\mu_*)=\mu_*-o(1)\). To see this, compare to the constant metric there and use \(\int_{B_g(z,s)} f\,dV_g=f(z)v_m s^m(1+O(s^\eta))\), uniform in \(z\) and \(s\le a\). Thus the probability of any omitted point with less than \(k\)-coverage is no more than
\[
 C(\ell+a/\ell)a^{-m}\mu_*^{2m+k-1}e^{-\mu_*}
 \ \le C'(\ell+a/\ell)\mu_*^{m+m/\eta}=o(1). \tag{5}
\]

In a retained cube with center \(z_Q\), freeze its metric matrix \(G_Q\), applying the linear map \(G_Q^{1/2}\) in chart coordinates. All relevant ball distances are within a factor \(1+O(\ell^\eta)\) of Euclidean lengths in these coordinates. For the lower length comparison, a path of length \(O(a)\) lies within coordinate distance \(O(a)\) of its start, so could only encounter metric matrices \(O(\ell^\eta)\) from \(G_Q\); for the upper comparison use the straight coordinate segment. Balls cannot enter from other coordinate cubes by the trim. The density in frozen coordinates is \(t f(z_Q)(1+O(\ell^\eta))\). Thus homogeneous Poisson processes of intensities \(t f(z_Q)(1\pm C\ell^\eta)\) and radii thresholds \(a(1\pm C\ell^\eta)\) sandwich by monotone coupling on the cube, extending each homogeneously outside it only for comparison (outside centers cannot cover trimmed targets in either model). The resulting targets satisfy the clearance hypothesis of (3) after a fixed choice of \(C_0\) and norm-equivalence constants. Since \(\mu_*\asymp\log(1/a)\), all these changes in \(\mu\) are \(o(1)\), and \(j(a,t f(z_Q))\) is modified by a \(1+o(1)\) factor uniformly. The hypotheses of (3) hold uniformly because \(\ell^m\sup j\to0\), all \(\mu(z)\asymp\mu_*\), and \(a/\ell\) beats log powers. Therefore each failure probability is \((1+o(1))\operatorname{vol}_{G_Q}(Q)j(a,t f(z_Q))\). Their maximum tends to zero, and their sum tends to \(\lambda\): the relative variation of \(j\) and density on each cube is \(1+o(1)\), and the omitted mass for the integral in (4) is at most \(C(\ell+a/\ell)\sup j=o(1)\). The events for trimmed cubes are independent by disjoint center regions. Their product and (5) prove the assertion. This argument also permits replacing the radius and scalar intensity parameters by \(1+o(1/\mu_*)\) factors.

### 3. Transfer to Hausdorff distance, normalization, and fixed count

A point \(x\in M\) with outward normal \(n_x\) has directional support deficit at \(y\in M\) given by \(s_x(y)=(x-y)\cdot n_x\). Uniform strict curvature and local graph Taylor expansion, with \(g\) the second fundamental form, give
\[
 s_x(y)=\tfrac12 d_g(x,y)^2(1+O(d_g(x,y)^\eta))
\]
near the diagonal. Indeed in coordinates at \(x\) the quadratic term is \(\frac12 G_x\) and its error \(O(|x-y|^{2+\eta})\). Freezing the metric along paths within \(O(|x-y|)\) compares \(d_g\) to the \(G_x\)-norm with relative error \(O(|x-y|^\eta)\), as above; compactness, strict supporting contact and uniform ellipticity ensure every sufficiently small cap lies in this diagonal neighborhood. The support function formula for Hausdorff distance gives \(H_{n,k}=\sup_x s_{x,(k)}\), where \(s_{x,(k)}\) is the \(k\)th smallest of the deficits at the sampled points. This follows by first maximizing over deletions in the support formula for the error; the finite supremum over deletions and the supremum over \(x\) commute. Thus the event \(H_{n,k}\le a^2/2\) is squeezed by full \(k\)-coverage with geodesic balls of radii \(a(1\pm C a^\eta)\), adjusting constants also to allow open balls and non-strict cap inequalities. Their limit in §2 is the same.

For Poisson mean \(n\), take \(Y=1\), \(a=[(u_n+x)/(n v_m f_*)]^{1/m}\). Then \(J(a,n)\) is precisely the left side of (1) with \(u_n+x\) replacing \(u_n\). The left side is strictly decreasing above \(m+k\), grows like \(n\) at that fixed lower endpoint, and tends to zero at infinity. Bounds \(c(1+u)^{-m/\eta}\le I(u)\le C\) prove \(u_n=\log n+O(\log\log n)\). In the probability weighting of \(I(u_n)\), \(r(z)\to1\) in probability: bounded \(r\) and an exponentially small upper bound on \(\{r\ge1+\epsilon\}\) beat the polynomial lower bound. Therefore \(I(u_n+x)/I(u_n)\to1\) for every fixed \(x\), and (4) gives \(J(a,n)\to e^{-x}\). This proves (2) for the Poissonized sample. Coupling prefixes of a single iid sequence, Poisson means \(n-n^{3/4}\) and \(n+n^{3/4}\) sandwich the count \(n\) with probability tending to one. At the same chosen threshold \(a\), these multiplicative intensity changes are \(1+o(1/\log n)\), so (4) remains unchanged. This proves (2) also at fixed size.

If the minimum set of \(f\) has positive \(g\)-volume \(V_*\), dominated convergence gives \(I(u)\to V_*\) and the \(O(1)\) term after \(\log n+(m+k-2)\log\log n\) is \(\log(c_m f_* V_* /(k-1)!)\). If the minima are finitely many nondegenerate \(C^2\) minima, Laplace's formula gives
\[
 u_n=\log n+(m/2+k-2)\log\log n+
 \log\!\left[\frac{c_m f_* (2\pi)^{m/2}}{(k-1)!}
  \sum_{f(z)=f_*}\det\nolimits_{g_z}(\operatorname{Hess}_z r)^{-1/2}\right]+o(1).
\]
Thus even strictly positive smooth nonoptimal densities may change the critical \(\log\log n\) coefficient, not just the leading curvature constant.
