# Gumbel fluctuations for the Brownian continuum cover time of a closed manifold

**Theorem (Dembo's Open Problem 10).** Let \(M\) be a smooth compact connected Riemannian manifold without boundary of dimension \(d\ge3\), volume \(V\), and let \(X\) have generator \(\Delta_M/2\). Write \(C_r\) for the time at which the whole manifold is within distance \(r\) of \(X[0,t]\). Define
\[
 \kappa_r=\tfrac12(d-2)|S^{d-1}|r^{d-2},\qquad \beta=d-2,\qquad
 \Gamma_d=\frac{(\beta/2)^d}{d!}\,\mathbb E|\det(\Theta_1,\ldots,\Theta_d)| ,
\]
where the \(\Theta_i\) are independent uniform unit vectors. Put \(L=\log(1/r)\), and let \(b_r\) be the large solution of \(b_r-d\log b_r=dL+\log(V\Gamma_d)\). Uniformly over starting points, and with convergence of all finite absolute moments,
\[
 \frac{\kappa_r}{V} C_r-b_r\ \Longrightarrow\ G,\qquad
 \mathbb P(G\le x)=\exp(-e^{-x}).
\]
Here \(b_r=dL+d\log L+\log(V\Gamma_d d^d)+o(1)\). In particular \(\kappa_r\mathbb E C_r/V=b_r+\gamma_{\mathrm E}+o(1)\) and \((\kappa_r/V)^2\operatorname{Var}(C_r)\to\pi^2/6\). The theorem also holds with the original open-ball first-passage convention. At this fluctuation scale, geometric data beyond dimension and volume do **not** enter; no claim is made about finer, vanishing-order corrections.

[Dembo, *Favorite Points, Cover Times and Fractals*, Saint-Flour 2003, published 2005, Open Problem 10, printed p. 13](https://link.springer.com/chapter/10.1007/11429579_1) asks for fluctuations and finer mean estimates for this continuum \(d\ge3\) model. [Dembo–Peres–Rosen 2003](https://doi.org/10.1214/EJP.v8-139) prove the first-order almost-sure cover law. [Goodman–den Hollander, Corollary 1.9 and §1.6.1](https://arxiv.org/pdf/1211.3630#page=9) prove a torus large-deviation law and suggest a Poisson heuristic, but not a finite-intensity limit or the logarithmic correction. Their Proposition 2.7 also gives Euclidean capacity additivity at diverging separation. [Belius 2013](https://arxiv.org/abs/1202.0190) gives the discrete torus Gumbel law; in particular there is no continuum near-site cluster to resolve there. [Dembo–Rosen–Zeitouni 2026](https://arxiv.org/abs/2610.03555) gives a randomly shifted Gumbel for the **two-dimensional** torus on its different scale. The local hyperplane geometry here uses the same ball-capacity variation as in the companion [mobile Poisson Brownian coverage](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/3354ebe13de0c252aa5e91e571d1fe92b492ba41/research/major-open-problems-2026-12-16/probability/konstantopoulos-mobile-brownian-coverage-gumbel.md); a single Brownian path has no independent spatial mark process. The key replacement is a uniform killed-eigenvalue law for joint voids, followed by factorial moments with a near/far decomposition.

## 1. Uniform small-target spectral and Green estimates

Use unnormalized volume \(dv\), and write \(\mathcal E(f)=\tfrac12\int|\nabla f|^2\,dv\), \(\bar f=V^{-1}\int f\,dv\). Let \(g_*>0\) be the ambient spectral gap. Throughout, \(K\) is a union of at most a fixed number of closed geodesic balls of comparable radii \(r\), with arbitrary overlaps. Let \(G_M\) be the mean-zero Green kernel of \(A=-\Delta_M/2\), so \(A_yG_M(x,y)=\delta_x-1/V\). Uniformly for \(a=\operatorname{dist}(x,y)\) small,
\[
 G_M(x,y)=\kappa_1^{-1}a^{2-d}(1+O(a)),\qquad
 |G_M(x,y)|\le C(1+a^{2-d}).                                      \tag{1}
\]
For a direct normalization and error check, the usual compact-manifold Gaussian heat-kernel upper bound for times at most one and exponential positive-time mixing give the second bound by integrating \(p_t-1/V\). Cut off the Euclidean fundamental solution \(\kappa_1^{-1}a^{2-d}\) inside the uniform injectivity radius. Its distributional \(A\)-image is \(\delta_x+E_x\), with \(|E_x(z)|\le C(1+\operatorname{dist}(x,z)^{2-d})\): in radial coordinates \(\Delta a=(d-1)/a+O(a)\), and the unit flux fixes the coefficient. Subtract its mean and correct the error by convolution with \(G_M\). The correction is bounded by \(C\), \(C(1+|\log a|)\), and \(C(1+a^{4-d})\), respectively in \(d=3,4,\ge5\); split into the two balls of radius \(a/2\) about \(x,y\), the remaining \(O(a)\) region, and dyadic annuli beyond \(2a\). These errors are \(O(a^{3-d})\), proving (1).

Define
\[
 I_M(K)=\inf_{\nu\in\mathcal P(K)}\iint G_M(x,y)\,d\nu(x)d\nu(y),
 \qquad C_M(K)=\inf\{\mathcal E(v):\bar v=0,\ v\ge1\ {\rm q.e.\ on}\ K\}.
\]
Here q.e. means outside a Sobolev-capacity-zero set. These are reciprocal. To see it, the obstacle minimizer exists by the Hilbert projection theorem on mean-zero \(H^1\) (Poincaré and the q.e. closed obstacle condition). Clip any minimizer from above at one and then send the clipped function \(w\) to \((w-\bar w)/(1-\bar w)\). This maintains feasibility and cannot increase energy; by uniqueness the minimizer \(v\) equals one q.e. on \(K\). For any smooth \(f\ge0\) on \(K\), the variation \(f-\bar f+\bar f v\) has mean zero and equals \(f\) q.e. on \(K\). The one-sided variational inequality says that the distribution
\[
 f\longmapsto \mathcal E(v,f)+C_M(K)\bar f
\]
is a positive measure \(e\) supported on \(K\), of mass \(C_M(K)\). Smooth tests vanishing on \(K\) allow both signs. The signed measure \(e-C_M(K)dv/V\) has Green potential \(v\). In general, for finite Green-energy probabilities, the potential of \(\nu-dv/V\) has energy \(\iint G_M\,d\nu d\nu\); this follows by integrating \(\|P_{t/2}^*\nu\|_2^2-1/V\) for \(t>0\), or by spectral expansion after smoothing. Such finite-energy measures act continuously on \(H^1\) and pair with quasi-continuous representatives: they vanish on capacity-zero sets by testing nonnegative cutoffs with arbitrarily small \(H^1\) norm, and smooth approximation with the \(H^1\) absolute-value contraction gives the pairing. Consequently \(\int v\,d\nu=1\), and energy Cauchy–Schwarz bounds the energy of \(\nu\) from below by \(1/C_M(K)\); equality holds for \(e/C_M(K)\). The small sets in use admit an obstacle competitor by smooth cutoff with mean below one.

Let \(\lambda_K\) be the bottom eigenvalue of the process killed on hitting \(K\). Its form is the Dirichlet energy on \(H^1\) functions zero q.e. on \(K\), extended by zero to \(M\). Testing with \(1-v\), and on the other side applying the obstacle bound \(\mathcal E(f)\ge C_M(K)\bar f^2\) to a first eigenfunction \(f\) together with the ambient Poincaré inequality, gives
\[
 \frac{C_M(K)/V}{1+C_M(K)/(Vg_*)}\le\lambda_K\le\frac{C_M(K)}V .       \tag{2}
\]
The usual killed form and its compact embedding apply to the open set \(M\setminus K\); no smoothness of intersections of the ball boundaries is required.

Here is the quantitative use of (1). Partition ball centers into groups, each of diameter \(O(D)\), whose different groups are separated by at least \(D\), with \(D/r\to\infty\), \(D\to0\). Denote by \(\widetilde K_i\) the union of balls of the same radii, centered at the normal-coordinate images of the centers of group \(i\), in the orthonormal chart at one such center. Throughout the \(O(D)\) chart the Riemannian metric is Euclidean to relative \(O(D^2)\); a small geodesic ball is bracketed between coordinate balls with its radius multiplied by \(1\pm O(D^2)\). The capacities of these two unions differ relatively by \(O(D^2)\) when the radii all are the same, and also for comparable radii. One way to see the latter, without assuming separation, is to bound the capacity difference by the sum of the differences for the individual concentric pairs: Newtonian capacity is strongly subadditive (test with maximum and minimum of equilibrium potentials), so if \(A_i\subseteq B_i\), then \(\operatorname{cap}(\cup B_i)-\operatorname{cap}(\cup A_i)\le\sum_i[\operatorname{cap}(B_i)-\operatorname{cap}(A_i)]\). The capacity of a group is at least a constant times \(r^{d-2}\) and at most a fixed number times that. Within the chart, (1) compares the whole probability energy multiplicatively with its Euclidean value to \(1+O(D)\), using the distance distortion. Between different groups the Green cross terms are bounded in absolute value by \(O(D^{2-d})\), by their separation minus two radii. Optimizing over the probability masses \(s_i\) of the groups uses \(\inf_{\sum_i s_i=1}\sum_i s_i^2/C_i=1/\sum_i C_i\), where \(C_i\) are the individual capacities. Formula (2) now gives
\[
 V\lambda_K=\left(\sum_i\operatorname{cap}(\widetilde K_i)\right)
             \bigl(1+O(D+(r/D)^{d-2}+r^{d-2})\bigr).               \tag{3}
\]
All constants are uniform for the stated fixed count. For single balls the sharper relative \(O(r+r^{d-2})\) follows directly without the cross term. In particular with \(D=rL^J\), \(J\) fixed but as large as needed, the relative error, multiplied by \(L\), is \(O(L^{-B})\) for any specified \(B\) by choosing \(J\) large.

We record the start-dependent prefactor, with all constants uniform over the target family. The second killed eigenvalue is at least \(g_*\) by min–max (view the killed form domain inside the ambient one), whereas \(\lambda_K\asymp r^{d-2}\). For a nonnegative \(L^2(dv)\)-normalized ground state \(\phi\), Poincaré gives
\(\|\phi-\bar\phi\|_2^2=O(r^{d-2})\), so \(\bar\phi=V^{-1/2}(1+O(r^{d-2}))\). The killed heat kernel is dominated by the ambient one and its time-one operator is uniformly bounded \(L^2\to L^\infty\). Apply it to \(\phi-\bar\phi\) and use the pointwise heat version of \(\phi\). This gives
\[
 \phi(x)=e^{\lambda_K}\left[\bar\phi\,\mathbb P_x(H_K>1)
                                  +O(r^{(d-2)/2})\right].
\]
This identity also defines the continuous-domain eigenfunction version used here, zero on \(K\). For starting distance at least \(r^{1/2}\) from all centers, \(\mathbb P_x(H_K\le1)=O(r^{(d-2)/2})\). Indeed, after a hit on an \(r\)-scale ball, expected occupation of its double-radius ball for the next \(O(r^2)\) time is at least \(c r^2\), uniformly on starting points in the ball. This follows by stopping the squared distance to the hit point at radius \(r/2\) and using \(\Delta\operatorname{dist}^2\le C\) to give a uniformly positive short stay probability. The ambient Gaussian bound bounds occupation until time two from \(x\) by \(C r^d\operatorname{dist}(x,\text{center})^{2-d}\). Union over the fixed number of targets. The positive-time smoothing bound applied to the orthogonal spectral part gives, for \(t\ge1\),
\[
 \mathbb P_x(H_K>t)
  =e^{-\lambda_K t}\phi(x)\int\phi\,dv+O(e^{-g_*(t-1)}),\qquad
 0\le \phi(x)\textstyle\int\phi\,dv\le C .                          \tag{4}
\]
Outside the stated exclusion the coefficient is \(1+O(r^{(d-2)/2})\). Thus (3) gives a uniform multiplicative avoidance asymptotic there when \(u=\kappa_r t/V\asymp L\), with arbitrary inverse log-power accuracy if only the capacity sum and \(J\) vary. At all starts an upper bound by a fixed constant times the same exponential suffices. For a singleton or for fixed numbers of targets in a group, all the displayed constants are independent of their configuration.

## 2. The microscopic vacancy cell

Let \(u=\kappa_r t/V=b_r+x\), with \(x\in\mathbb R\) fixed. We allow detection radius \(\rho=r(1-\zeta/u)\), for fixed \(\zeta\ge0\), so \(u_\rho=\kappa_\rho t/V=u-\beta\zeta+o(1)\). For a fixed list of tangent offsets \(y_i\) around a center \(z\), consider the radius-\(\rho\) balls at \(z\) and at the normal-coordinate positions \(ry_i/u\). In units of \(r\), their union has radial function about zero
\[
 1-\zeta/u+u^{-1}\max(0,\max_i y_i\cdot\theta)+O(u^{-2}).
\]
The Euclidean capacity of the unit ball with Lipschitz radial perturbation \(1+\delta f\) is
\[
 \kappa_1\bigl(1+\delta\beta\textstyle\int f\,d\sigma+O(\delta^2)\bigr),       \tag{5}
\]
uniformly for bounded Lipschitz data. For a proof, pull back the exterior Dirichlet integral by \(r'\mapsto r'+\delta\chi(r') f(\theta)\) with \(\chi=1\) near the sphere and compact support in the radial coordinate. The coefficient perturbation is \(O(\delta)\) in sup norm. Subtract the pulled-back and original minimizing equations and test by the difference of the potentials, giving \(O(\delta)\) gradient difference in \(L^2\), hence \(O(\delta^2)\) energy error when testing the pulled-back minimum with the original radial potential \(v(r')=(r')^{2-d}\). Tangential derivatives enter this test only at second order. The first variation is \(\tfrac12(d-2)^2\int f\,dS\): its radial integral is the integral of \(-(\chi(r')(r')^{d-1}|v'(r')|^2)'\), divided by two. This gives (5). Sandwiching the \(O(u^{-2})\) radial error by constant perturbations preserves the estimate. Chart distortion is already covered by (3), and bounded perturbations of the offsets tending to zero do not change the limiting answer.

Denote the event of not hitting a ball by the vacancy of its center. For the stated offsets the conditional probability of their joint vacancy given vacancy of \(z\) converges, uniformly for bounded offsets and starts away as in §1, to
\[
  \exp\left[-\beta\int \max(0,\max_i y_i\cdot\theta)\,d\sigma(\theta)\right].       \tag{6}
\]
For any fixed number of centers separated by more than \(D=rL^J\), these joint membership laws factor asymptotically across their respective neighborhoods, conditional on vacancy at all the centers: apply (3)–(5) to the union and subtract the base exponent. For fixed lists, inclusion–exclusion also gives the nonvacancy patterns.

For later use the capacity increment for two equal balls with center separation \(s\) is at least \(c r^{d-2}\min(s/r,1)\) in Euclidean coordinates, uniformly for radii comparable to \(r\). For small \(s/r\) this is (5) with \(f=(\theta\cdot \widehat y)_+\). For separation bounded below in units of \(r\), the far side of the second ball contains a fixed relative subball separated from the first by a fixed positive relative distance. The Newtonian cross energy of its equilibrium probability with that of the first ball is strictly smaller than the self energy of the first, by the explicit ball potential. Mixing a small fixed fraction of this subball probability into the first lowers energy by a uniform relative amount, hence increases capacity by that amount. This works also for arbitrarily large separation. In particular for two points in a group linked at scale \(D\), (3)–(4) give joint vacancy at most
\[
 C e^{-u_\rho}e^{-c_0u\min(s/r,1)}.                                  \tag{7}
\]
The error in the exponent is bounded uniformly; normal-coordinate distortions do not affect a fixed fraction of the increment, with the baseline distortion absorbed by (3). The analogous bound \(C e^{-ku_\rho}e^{-c_0u\min(s/r,1)}\) holds for \(k\) centers mutually separated by \(D\) and an additional point within \(r\) of the first, by using groups separated at least \(D/2\). These upper bounds hold for every start.

To interpret (6), take a stationary isotropic Poisson hyperplane process in Euclidean space, with plane intensity \(\beta\,\sigma(d\theta)\,da\) for \(\{y:y\cdot\theta=a\}\), \(a>0\), with direction oriented toward the plane from zero. Its zero cell \(Z\) has precisely the finite membership law (6), because a plane excludes at least one test point exactly for offsets shorter than the displayed maximum. Planes in finitely many disjoint direction cones can enclose each rational point, so all cells have bounded closure. Every cell has a unique vertex minimizing a fixed generic linear functional. At each vertex the generic position of the \(d\) incident planes gives exactly one adjacent cell minimized there: its tangent orthant has all extreme rays increasing this functional. The vertex intensity, by the Poisson formula for \(d\) incident planes, is \(\Gamma_d\): parametrize each plane also by signed \(a\), with intensity \((\beta/2)\sigma\,da\); the offset-to-intersection Jacobian is \(|\det(\Theta_i)|\). Thus \(\Gamma_d\) is also the cell-center intensity.

For invertible real \(A\) let \(p_c(A)\) be the probability that \(Z\cap cA\mathbb Z^d\) has no point earlier than zero in the lexicographic order of its original integer coordinates. The law of a finite test is continuous in \(A\) by (6) and inclusion–exclusion, and the tails are bounded on compact invertible matrix families by summing \(C\exp(-c' c|j|)\) over the omitted lattice vectors, so \(p_c(A)\) is continuous there. Also
\[
   \frac{p_c(A)}{c^d|\det A|}\longrightarrow\Gamma_d\quad(c\downarrow0),
   \qquad 0\le \frac{p_c(A)}{c^d|\det A|}\le\Gamma_d .                 \tag{8}
\]
Indeed shift the lattice uniformly in its fundamental cell and select the lexicographically least hit in each mosaic cell. By stationarity and averaging the shift, the representative intensity is the left side in (8). Match each chosen point to the fixed minimizing vertex of its mosaic cell. The intensity of these retained cell centers is identical by stationary mass transport, and is bounded by \(\Gamma_d\). Every cell contains an interior ball, so eventually every translate of the mesh hits a specified cell. Dominated convergence for the number of cell centers in a unit cube proves (8). General position and stationarity ensure that grid sites on cell walls have zero probability.

## 3. Sharp Poisson rare-cluster counting on the manifold

Use a finite collection of coordinate maps of open cubes \(U_j\) with compact closure in larger charts, covering \(M\). Partition by assigning each point to the first \(U_j\) that contains it; call these sets \(R_j\). Their boundaries are contained in finitely many compact smooth chart faces and their subfaces. For fixed \(c>0\), in the \(j\)th chart take the grid of step \(h=cr/u\), retaining every point in the coordinate image of \(R_j\) and every grid point within \(h\sqrt d\) in coordinate distance of that image. For small \(r\) these halo points still lie in the extended chart. Duplicate physical centers, if present, can retain distinct ordered grid labels. Uniform chart Lipschitz bounds give \(O(h^{-d})\) centers in total, \(O((1+s/h)^d)\) in any metric ball of radius \(s\ge h\), and a covering distance at most \(C_0h\). Centers within \(2r\) of the partition boundaries are \(O(r h^{-d})\), by tubular-neighborhood volume \(O(r)\) and using the \(O(h)\) coordinate cell of each such center. Away from this strip a radius-\(r\) neighborhood sees only its own chart's mesh.

Order globally by chart and then lexicographically by integer coordinates. A representative is a vacant grid center with no earlier vacant grid center within distance \(r\), including coincident labels. Distinct representatives have separation \(>r\); the grid is fully covered if and only if there are no representatives. These representatives do not simply count all vacant mesh sites: the microscopic cluster around a vacant site produces a whole zero-cell lattice sample. Nor is an unproved bijection with actual connected continuum components used below.

For a grid center \(z\) in the interior of a chart's assigned set, let \(A_z\) be the differential of its parametrization, expressed in an orthonormal frame. The tangent offsets on the \(r/u\) scale are \(c A_z j+o(1)\) for finite lists of grid indices \(j\). Consider an ordered \(k\)-tuple, away from the boundary strip and distance at least \(r^{1/2}\) from the starting point, with all separations \(>D=rL^J\). First test each representative's condition only against lex-earlier offsets \(|j|\le m\), with \(m\) fixed. By (6), (3)–(4) and finite inclusion–exclusion the probability that all centers are vacant and pass these tests, divided by \(e^{-ku_\rho}\), tends uniformly to the product of their finite zero-cell test probabilities. For any omitted offset within physical distance \(r\), there is the joint upper from (7) with baseline \(e^{-ku_\rho}\). Chart bi-Lipschitz constants give a total omitted-test error at most \(C_k e^{-ku_\rho}\sum_{|j|>m}e^{-c_2c|j|}\). Let \(m\to\infty\) after \(r\to0\). Thus the exact joint representative probability equals
\[
 e^{-ku_\rho}\left(\prod_{i=1}^k p_c(A_{z_i})+o(1)\right)              \tag{9}
\]
in this separated interior region, with uniform absolute error in the parentheses. Far tuples involving boundary or starting-point exclusions contribute \(o(1)\) to the sum: their vacant probability is at most \(C_k e^{-ku_\rho}\) by (3)–(4), and the excluded fraction of mesh sites is \(O(r+r^{d/2})\).

For near tuples, those with any separation at most \(r\) have zero joint representative probability. For the others form the graph linking centers at distance at most \(D\). If it has \(q<k\) components, at least one contains a pair of distance \(>r\). Each component is in a normal chart of diameter at most \(kD\). Its capacity is at least one ball capacity, and the nontrivial component's is greater by a fixed relative amount by the two-ball increment. By (3)–(4) the joint vacancy probability is at most \(C_k e^{-(q+\delta)u_\rho}\) for fixed \(\delta>0\). There are at most \(C_k h^{-dq}(1+D/h)^{d(k-q)}\) such ordered tuples (choose one center per component and all other points along a spanning tree). Since \(h^{-d}e^{-u_\rho}=O(1)\) and \(D/h\) is polynomial in \(L\), their contribution tends to zero. This argument uses the one-path joint void law, not any independence of disjoint regions.

Now sum (9). The subset of ordered tuples omitted by separation has negligible contribution to the product Riemann sums by the same mesh count (or by the \(O(D^d)\) fraction for any pair). Consequently all factorial moments of the representative count tend to those of a Poisson random variable of mean
\[
 \frac{e^{-x+\beta\zeta}}{V\Gamma_d}\,I_c,\qquad
 I_c=\frac{1}{c^d}\sum_j\int_{\mathrm{coordinate}(R_j)}
                  p_c(A_z)\,d(\mathrm{coordinate}\ z).
\]
Indeed \(r^{-d}u^d e^{-u}\to e^{-x}/(V\Gamma_d)\) by the defining equation for \(b_r\). Compact coordinate-cell Riemann sums are valid since the boundaries are null and \(p_c(A_z)\) is continuous up to the chart pieces. All factorial-moment errors are uniform in the starting point. The Poisson distribution is moment determinate, so this gives the probability of zero representatives (or use even and odd Bonferroni truncations directly). Equation (8) and the volume Jacobian \(|\det A_z|\) give \(I_c\to V\Gamma_d\).

If the continuum is covered at radius \(r\), then the grid is covered at that radius. Conversely if the grid is covered at radius \(r-C_0h\), the continuum is covered at radius \(r\). Apply the two zero-count limits with \(\zeta=0\) and \(\zeta=C_0c\), respectively, and then let \(c\downarrow0\). Both converge to \(\exp(-e^{-x})\). For closed balls this is exactly the event \(C_r\le t\): the largest distance to \(X[0,t]\) is a continuous nonincreasing function of \(t\). If the cover time is defined as the supremum of open-ball first entry times, it is between the closed-ball cover times at \(r\) and any \(r'<r\), by path continuity and the strict inclusion. For instance \(r'=r(1-r)\) changes the normalized centering and scale by \(o(1)\). This proves the claimed law in both conventions.

## 4. Moment bounds throughout the fluctuation window

For the right tail use \(h=r/b_r\) and the radius \(r-(C_0+1)h\) to cover the continuum strictly from a covered mesh, with \(O((b_r/r)^d)\) points. The singleton version of (3) gives \(\lambda_{\rm ball}\ge(\kappa_r/V)(1-C/b_r)\), uniformly, and (4) gives an everywhere upper by a constant times \(e^{-t\lambda_{\rm ball}}\) for \(t\ge1\). At \(u=b_r+s\), \(s\ge0\), the union bound is \(C e^{-s/2}\), since \((b_r/r)^d e^{-b_r}=1/(V\Gamma_d)\) and \(b_r\to\infty\).

For the left tail keep \(h=r/b_r\) and radius \(r\), and let \(N\) count all vacant grid sites after discarding centers within \(r^{1/2}\) of the start. With \(u=b_r-s\in[b_r/2,b_r]\), (3)–(4) give \(\mathbb E N\asymp h^{-d}e^{-u}\asymp e^s\) uniformly. For site pairs separated by \(D=rL^J\) or more, the joint probability is the product of marginals times \(1+O(L^{-B})\), uniformly here for arbitrary \(B\) by choosing \(J\) large enough, using the explicit errors (3)–(4). The contributions of closer pairs to the sum of joint probabilities are \(O(\mathbb E N)\): for \(s'\le r\), sum (7) over the mesh around either point, with a bounded sum using \(u h/r\ge1/2\) and the uniform mesh ball count; for \(r<s'\le D\), use \(C h^{-d}(1+D/h)^d e^{-u}e^{-c u}=o(\mathbb E N)\). Include coincidence labels in the first estimate. Hence \(\operatorname{Var}(N)\le C\mathbb E N+O(L^{-B})(\mathbb E N)^2\). Coverage requires \(N=0\), so
\[
 \mathbb P(C_r\le V(b_r-s)/\kappa_r)\le C e^{-s}+C_B L^{-B}
                    \quad(0\le s\le b_r/2).
\]
For \(b_r/2<s\le b_r\) bound by the endpoint using monotonicity, and the left tail is impossible for \(s>b_r\). Integrate the two tails against powers of \(s\), taking \(B\) arbitrarily large. This proves uniform integrability of every finite absolute power as \(r\downarrow0\), including for open-ball coverage by the same upper and lower bounds. The stated expectation and variance follow.
