# Sharp sidedness and limit shape for anisotropic Poisson line cells

**Original targets and scope.** Bonnet–Calka–Reitzner, *Cells with many facets in a Poisson hyperplane tessellation*, Adv. Math. 324 (2018), 203–240, [published p. 205](https://arxiv.org/pdf/1608.07979#page=3), prove bounds of order \(-2n\log n/(d-1)+\Theta(n)\) for the log sidedness probability and explicitly ask for \(-2n\log n/(d-1)+cn+\Theta(\log n)\). We prove an exact equivalent in dimension two for every strictly positive \(C^1\) directional density. Also, Hug–Schneider, [*Poisson Hyperplane Tessellations* (2024), Chapter 13](https://doi.org/10.1007/978-3-031-54104-9_13), p. 327, Note 2 to §13.4, still poses the isotropic many-facet ball-shape conjecture for typical and zero cells; we prove both in dimension two and give the anisotropic limit explicitly. Hilhorst–Calka, [*Random line tessellations of the plane* (2008), arXiv:0802.1869, (1.2), (1.6), (1.8)](https://arxiv.org/pdf/0802.1869#page=6), anticipated our isotropic equivalents and discuss the round limit. They explicitly distinguish their nonrigorous perturbative derivation (printed pp. 5–6); Hug–Schneider p. 327 makes the same distinction. [Miles (1995)](https://doi.org/10.1017/S0001867800026938) is an earlier heuristic antecedent for a round many-sided cell, as also discussed by Hug–Schneider in those notes. Neither the isotropic predicted constants nor the qualitative prediction are new. The rigorous closure-density method and the full smooth anisotropic equivalents/shapes are the contributions. The results do not treat \(d\ge3\), atoms, or the separate area-tail refinement of Kendall's problem.

## Statement and normalization

Write \(u(\theta)=(\cos\theta,\sin\theta)\), \(v(\theta)=u'(\theta)\). An **unoriented** line is \(\{x:x\cdot u(\theta)=h\}\) for \(\theta\in[0,\pi)\), \(h\in\mathbb R\). Its Poisson intensity is \(a(\theta)\,d\theta\,dh\), with \(a>0\) of class \(C^1\) and extended \(\pi\)-periodically. Let \(\xi\) be the intensity of cell centers (one translation-equivariant center per cell), \(Z\) the typical cell for this counting intensity, and \(Z_0\) the cell containing the origin. Let \(N\) denote the number of sides and \(\mathcal H(K)\) the mean number of Poisson lines meeting \(K\). Translation-invariant shape can be represented by subtracting the Steiner point and dividing by \(\mathcal H(K)\).

Set
\[
 b(\theta)=\tfrac14\int_0^{2\pi}|\sin(\theta-\varphi)|a(\varphi)\,d\varphi,\quad
 q=\sqrt{a/b},\quad T=\int_0^{2\pi}q,\quad
 w=v/b,\quad M=\frac1T\int_0^{2\pi}q\,ww^\top.
\]
Here \(b>0\) solves \(b''+b=a\), and \(M\) is positive definite. The cell intensity is
\[
 \xi=\tfrac12\int_0^\pi\!\int_0^\pi a(\theta)a(\varphi)|\sin(\theta-\varphi)|\,d\theta\,d\varphi .
\]
Let \(K_*\) have surface area measure \(q(\theta)/(Tb(\theta))\,d\theta\), with Steiner point zero; equivalently, trace its boundary from any starting point using the derivative \(qv/(Tb)\) in angle. This density is positive and \(\pi\)-periodic, so this is a closed strictly convex curve, unique up to translation. It has \(\mathcal H(K_*)=1\). Then
\[
 \boxed{\quad
 P(N(Z)=n)\sim
 \frac{2}{3\pi\xi\sqrt{\det M}}\frac{T^{2n}}{n(2n)!},
 \qquad
 \frac{P(N(Z_0)=n)}{P(N(Z)=n)}
      \sim \xi\, |K_*|\, n^2 .
 \quad} \tag{1}
\]
For either cell, conditional on \(N=n\), the normalized shape converges in probability in Hausdorff distance to \(K_*\). In particular the sought log asymptotic is \(-2n\log n+(2+2\log(T/2))n-\frac32\log n+O(1)\) for the typical cell, with \(\frac12\log n\) for the zero cell. For \(a\equiv\lambda\), \(b=\lambda\), \(T=2\pi\), \(M=I/(2\lambda^2)\), \(\xi=\pi\lambda^2\), \(K_*\) is a disk of radius \(1/(2\pi\lambda)\), and with \(p_n^{(0)}=2(4\pi^2)^{n-1}/(2n)!\) the two probabilities are respectively \((8/(3n))p_n^{(0)}(1+o(1))\) and \((2n/3)p_n^{(0)}(1+o(1))\).

## 1. Exact angular–length disintegration

The lines have no parallel pairs or triple intersections a.s. Every cell is bounded a.s.: around any given rational point there are, almost surely, lines at finite distances with directions in each of a finite family of small intervals providing bounded intersection; every cell interior contains a rational point. The origin is almost surely not on a process line. The line complement has precisely one cell with highest vertex at each crossing (the downward sector), and each cell has precisely one highest vertex. The formula for \(\xi\) follows by two-line Mecke and the offset-to-intersection determinant \(|\sin(\theta-\varphi)|\). Any other equivariant center gives the same intensity and typical law for translation-invariant statistics by stationarity (or by integrating the free translation below). Also \(E|Z|=1/\xi\) and the zero-cell law for translation-invariant observations is the area-biased typical law, by integrating the possible center locations that put the origin in the cell.

For a polygon with outward normals \(\theta_i\) in counterclockwise order, let \(\alpha_i\in(0,\pi)\) be their successive cyclic gaps, \(\ell_i>0\) its side lengths, and \(p\) its starting vertex, the intersection of sides \(n\) and 1. Translation-invariant Crofton integration gives
\[
 \mathcal H(P)=\int_0^{2\pi}a(\theta)h_P(\theta)\,d\theta
             =\sum_i b(\theta_i)\ell_i.
\]
The first identity integrates the offset interval of intersecting lines; the second uses \(a=b+b''\) and the curvature measure \(h_P+h_P''=\sum_i\ell_i\delta_{\theta_i}\). In detail the latter identity holds distributionally since between successive normals the support function is that of a fixed vertex, with derivative jumps exactly the edge lengths.

The closing condition is \(\sum_i\ell_i v(\theta_i)=0\). Positive lengths satisfying it and cyclic gaps \(<\pi\) give exactly the convex polygons with all these sides: for the normal of any side, the projections of successive edge directions first are negative and then positive along the remaining circuit, so each vertex lies in the required supporting half-plane, strictly except for the side endpoints. Fix angles and identify the \(n\) offsets by the \(n\) variables \((p,\ell_1,\ldots,\ell_{n-2})\), with last two lengths determined by closure. The offsets \(h_1,h_n\) depend only on \(p\), with determinant \(\sin\alpha_n\) in absolute value. The row \(h_{j+1}=u(\theta_{j+1})\cdot(p+\sum_{i\le j}\ell_i v(\theta_i))\) has new diagonal \(\sin\alpha_j\), \(1\le j\le n-2\). Solving the last two lengths against the two-component closing constraint divides by \(\sin\alpha_{n-1}\). Thus the positive-length and translation density for the offsets can be written
\[
 \prod_i\sin\alpha_i \ d^2p\ 
 \delta^{(2)}\!\Big(\sum_i\ell_i v(\theta_i)\Big)\prod_i d\ell_i. \tag{2}
\]
Here the delta notation means exactly integration on the linear closing subspace by eliminating two lengths, divided by their absolute two-dimensional determinant.

The \(n\)-fold Poisson Mecke formula for a possible \(n\)-sided cell has factor \(1/n!\) for labeling. Sum over the two choices of outward orientation of each unoriented line; this changes its normal domain to \([0,2\pi)\) with signed offset, **without** a further factor. Retain precisely tuples bounding a polygon with all sides and no other line hitting its interior, the latter event having probability \(e^{-\mathcal H(P)}\). Integrating its free translation \(p\) with the cell center restricted to a unit-area window gives 1. Put \(e_i=b(\theta_i)\ell_i\). The remaining length density is
\[
 \prod_i b(\theta_i)^{-1}\,
 \delta^{(2)}\!\left(\sum_i e_i w(\theta_i)\right)\prod_i e^{-e_i}\,de_i .
 \tag{3}
\]
In particular it integrates to \(\prod b(\theta_i)^{-1} f_{\theta,n}(0)\), where \(f_{\theta,n}\) is the density of \(\sum E_iw(\theta_i)\) for independent rate-one exponentials. At zero it is interpreted by the exact elimination in (2); for generic angles this is the same value as the continuous convolution density. Indeed conditional on all but two independent directions, the contribution is an exponential density on their open cone. The probability of landing on either boundary line is zero since some remaining direction is not parallel to that line, and dominated convergence applies.

Finally let \(U(\theta)=\int_0^\theta q(\varphi)\,d\varphi\) be the circular coordinate of period \(T\), and \(\beta_i=U(\theta_{i+1})-U(\theta_i)\) modulo the circle. Pick the initial \(U_1\) uniformly on \([0,T)\), independently of \((\beta_i/T)_{i=1}^n\) with the Dirichlet law of all parameters 2, and read the remaining angles by these gaps. Cyclic ordering replaces the \(1/n!\) integral by \(1/n\) times integrating one marked first angle and the cyclic gaps: each ordered set then has \(n\) choices of mark. In the \(U\) coordinate the angle factor \(a/b=q^2\) in (2)–(3) combines with \(d\theta=dU/q\). Since \(\int_{\beta_i>0,\sum\beta_i=T}\prod\beta_i\,d\beta_1\cdots d\beta_{n-1}=T^{2n-1}/(2n-1)!\), we have the exact formula
\[
 P(N(Z)=n)=\frac{T^{2n}}{\xi\,n(2n-1)!}\ \mathbb E\!\left[R_n f_{\theta,n}(0)\right],
 \qquad
 R_n=\mathbf1_{\max\alpha_i<\pi}\prod_i \frac{q(\theta_i)\sin\alpha_i}{\beta_i}. \tag{4}
\]
Keeping length observables inside (3) instead of integrating gives the corresponding joint law with the same normalization.

## 2. Uniform closure local limit and the factor \(2/3\)

Realize the Dirichlet increments as \(\beta_i/T=G_i/\sum G_i\), with iid Gamma(shape 2, rate 2) variables \(G_i\). The event
\[
 \mathcal E_n=\left\{\max_{k\le n}\left|\sum_{i\le k}\beta_i/T-k/n\right|
                           \le n^{-1/4}\right\}
\]
has complement of probability \(O(n e^{-c\sqrt n})\). This follows by Chernoff for sums of the \(G_i-1\) at threshold a small constant times \(n^{3/4}\), uniformly for \(k\le n\), followed by the union bound and division by \(\sum G_i\). On \(\mathcal E_n\), the angles are uniformly close to the deterministic inverse-\(U\) mesh with the same phase, and the maximal gap tends to zero. Because \(q\) is positive \(C^1\), the uniform small-gap expansion is
\[
 \log\frac{q(\theta_i)\sin\alpha_i}{\beta_i}
   =-\tfrac12(\log q)'(\theta_i)\alpha_i + o(\alpha_i).
\]
The remainder is uniform in the initial angle. The leading terms sum to \(o(1)\) by periodicity and the mesh bound, so \(R_n\to1\) uniformly on \(\mathcal E_n\). More generally, the product with \(\sin\alpha_i\) replaced by \(\alpha_i\) is bounded by \(\exp(2\pi\|(\log q)'\|_\infty)\) for all gaps. On configurations with \(\max\alpha_i<\pi\), the density of \(E_iw_i+E_{i+1}w_{i+1}\) is bounded by \(b_i b_{i+1}/\sin\alpha_i\); convolution with the remaining variables cannot increase this bound. Choose \(i\) at a **largest \(\beta_i\)**. Its factor \(\sin\alpha_i\) in \(R_n\) cancels the possible singularity, and the resulting \(1/\beta_i\le n/T\) gives \(R_n f_{\theta,n}(0)\le C n\). Therefore \(n\,\mathbb E[ R_n f_{\theta,n}(0)\mathbf1_{\mathcal E_n^c}]=o(1)\).

Let \(m_n=\sum_i w(\theta_i)\), \(M_n=n^{-1}\sum_i w(\theta_i)w(\theta_i)^\top\). On \(\mathcal E_n\) we have \(M_n\to M\) uniformly. In every direction \(\omega\), a fixed positive fraction of indices satisfy \(|\omega\cdot w_i|\ge c\), uniformly in \(|\omega|=1\), because the mesh samples a continuous positive density on the whole circle and \(b\) is bounded above. The same property holds on either parity of indices. For the centered sum divided by \(\sqrt n\), the modulus of its characteristic function at \(y\) is thus bounded by \((1+c|y|^2/n)^{-cn}\); this has a common integrable majorant for sufficiently large \(n\), using monotonicity of \((1+x/n)^n\). The centered logarithm at bounded \(y\) is \(-y^\top M_ny/2+O(|y|^3/\sqrt n)\), by expanding the exponential characteristic functions. Consequently the characteristic functions converge in \(L^1(\mathbb R^2)\), uniformly in the good arrays, to \(e^{-y^\top M y/2}\). Fourier inversion, also uniform in the evaluation point, proves
\[
 n f_{\theta,n}(0)=\frac{\exp[-m_n^\top M^{-1}m_n/(2n)]}
                         {2\pi\sqrt{\det M}}+o(1)\quad\text{on }\mathcal E_n . \tag{5}
\]

For the mean in (5) put \(W(x)=w(U^{-1}(Tx))\), a periodic \(C^1\) function; \(W(x+1/2)=-W(x)\). The Dirichlet cumulative process has centered \(\sqrt n\)-fluctuations tending uniformly in law to \(B(t)/\sqrt2\), for \(B\) a standard Brownian bridge, by Donsker and division by the sample mean of \(G_i\). Conditional on phase \(x_0=U_1/T\), Taylor expansion of \(W\) plus the Riemann sum (its average is zero) gives
\[
 m_n/\sqrt n\ \Longrightarrow\
 \frac1{\sqrt2}\int_0^1 W'(x_0+t)B(t)dt
 =-\frac1{\sqrt2}\int_0^1 W(x_0+t)\,dB(t).
\]
For clarity, the total Taylor remainder after division by \(\sqrt n\) is bounded by \(\sqrt n\max|\Delta_i|\) times the modulus of continuity of \(W'\) at \(\max|\Delta_i|\), where \(\Delta_i=\sum_{j<i}\beta_j/T-(i-1)/n\); this tends to zero in probability. The unperturbed Riemann-sum error contributing to \(m_n/\sqrt n\) is \(O(n^{-1/2})\). All these bounds are uniform in phase. The last stochastic integral is a centered Gaussian with covariance \(M/2\), because the bridge correction is zero when \(\int_0^1 W=0\) and \(\int_0^1 WW^\top=M\), independently of phase. Hence the expected exponential in (5) tends to \(2/3\) (two dimensions). Combined with bad-array domination,
\[
 n\,\mathbb E[R_n f_{\theta,n}(0)]\longrightarrow \frac1{3\pi\sqrt{\det M}}. \tag{6}
\]
Substituting this in (4) proves the first equivalent in (1).

## 3. The shape and Crofton area bias

We need shape under the length law with closure imposed, not just the unconditioned exponential law. On \(\mathcal E_n\) the sum \(\sum_{i\in I} E_iw_i\) for either parity set \(I\) of indices has density bounded by \(C/n\), by the same Fourier majorant without using convergence. Under the unconditioned exponential law, the event
\[
 \max_{k\le n}\left|\sum_{\substack{i\le k\\i\in I}}(E_i-1) w_i\right|>\epsilon n
 \quad\text{or}\quad
 \left|\sum_{i\in I}(E_i-1)\right|>\epsilon n
\]
has probability \(O_\epsilon(n^{-1})\), by the \(L^2\) maximal inequality and boundedness of \(w\). Integrating this event on the closure subspace weights it by the opposite parity density at the negative of its vector sum, so the unnormalized weight is \(O_\epsilon(n^{-2})\). This conditioning step is just convolution, or integration of the two-coordinate delta by (3). Then \(R_n\) is bounded on \(\mathcal E_n\), its bad-set weighted contribution is \(o(n^{-1})\), and (6) normalizes the law. Union over the two parities shows both that \(\sum E_i/n\to1\) and that the centered edge partial sums divided by \(n\) approach zero uniformly in index, in probability under the exact law given \(N=n\).

After translation by the marked initial vertex, the boundary vertices divided by \(n\) therefore approach uniformly the curve \(t\mapsto\int_0^t W(x_0+s)\,ds\) by the good mesh and uniform Riemann sums. Its image, as the phase varies, consists of translates of one convex curve: the derivative is in direction \(v(\theta)\) and the length element is \(q(\theta)/(Tb(\theta))d\theta\). Taking convex hulls and using continuity of the Steiner point proves the stated Hausdorff convergence even after division by \(\mathcal H(P)=\sum E_i\) instead of \(n\).

The radial decomposition of (3) under \(r=\sum e_i\) and \(e_i/r\) gives \(r^{n-3}e^{-r}dr\) times the measure on normalized shapes, because the delta has degree \(-2\). To justify this without formal delta calculus, ordinary positive-orthant coordinates contribute \(r^{n-1}dr\) and the two linear constraints remove \(r^2\), or equivalently the \((n-2)\)-dimensional closing cone in (2) scales its volume by \(r^{n-2}\). Thus the normalized shape and \(\mathcal H\) are independent given \(N=n\) for the typical cell and the latter is Gamma(shape \(n-2\), rate 1). This is the classical complementary theorem of [Miles (1971)](https://doi.org/10.2307/1426328), see [Bonnet–Calka–Reitzner, Theorem 2.2](https://arxiv.org/pdf/1608.07979#page=10), here in the same coordinates.

On the slice \(\mathcal H=1\) the perimeter is bounded by \(1/\min b\), so area is uniformly bounded by isoperimetry. Normalized area converges in expectation to \(|K_*|\). Area Palm bias gives \(P(N(Z_0)=n)=\xi E[|Z|\mathbf1_{N(Z)=n}]\), with \(E[|Z|\mid N=n]=(n-2)(n-1)E[|Z|/\mathcal H(Z)^2\mid N=n]\). This proves the second equivalent in (1). On the normalized shape, the bias multiplies by normalized area, uniformly bounded with expectation tending to a positive number, so shape convergence transfers to the zero cell. The size given \(N=n\) is then Gamma(shape \(n\), rate 1), independent of normalized shape, since area bias multiplies the radial density by \(r^2\).

**Other prior.** [Calka (2003), DOI 10.1239/aap/1059486817](https://doi.org/10.1239/aap/1059486817) gives exact finite-\(n\) integral laws for isotropic models. Equations (2)–(4) are an exact stochastic-geometric change of variables in the classical Mecke/empty-polygon representation; compare the angle–side factors in [Kovalenko (1998), §3](https://scispace.com/pdf/on-certain-random-polygons-of-large-areas-uk4mu36joa.pdf#page=5). No new claim is made for that representation alone. Targeted follow-up searches for rigorous isotropic sidedness or asymptotic smooth anisotropic sidedness reached the above sources and bounds; the 2024 monograph explicitly records the nonrigorous isotropic antecedent. The many-facet shape event is not conditioning on large area or large inradius.
