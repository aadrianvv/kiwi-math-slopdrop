# Continuum cover fluctuations for transient-index stable subordination

Let \(M\) be a smooth closed connected \(d\)-dimensional Riemannian manifold of volume \(V\), and fix \(0<\alpha<\min(2,d)\). Let \(B\) have generator \(\Delta_M\), and let \(S_t\) be an independent stable subordinator with \(\mathbb E e^{-uS_t}=e^{-tu^{\alpha/2}}\). Thus \(X_t=B_{S_t}\) has negative generator \(A=(-\Delta_M)^{\alpha/2}\), with Euclidean characteristic function \(e^{-t|\xi|^\alpha}\). In particular the result applies to processes with jumps on circles for \(\alpha<1\), and on compact surfaces for all \(0<\alpha<2\).

Write \(\beta=d-\alpha\), and set
\[
 c_{d,\alpha}=\frac{\Gamma((d-\alpha)/2)}
                   {2^\alpha\pi^{d/2}\Gamma(\alpha/2)},\qquad
 \kappa_r=r^\beta\frac{\Gamma(d/2)}
           {c_{d,\alpha}\Gamma(\alpha/2)\Gamma(1+(d-\alpha)/2)},\qquad
 \Lambda=\frac{(\beta/2)^d}{d!}\,\mathbb E|\det(\Theta_1,\ldots,\Theta_d)| ,
\]
where the directions are uniform on the sphere and independent, also in \(d=1\). Here \(\kappa_r\) is the Euclidean energy capacity of the radius-\(r\) ball for the stated generator. In fact its potential kernel is \(c_{d,\alpha}|x-y|^{-\beta}\), and one divides the bare-kernel capacity in [Nolan–Audus–Douglas, Appendix (A.2)](https://arxiv.org/pdf/2311.13730#page=13) by \(c_{d,\alpha}\).

For a region \(U\), put \(F_t(U)=\sup_{y\in\bar U}\operatorname{dist}(y,X[0,t])\). Define its cover time \(C_r(U)=\inf\{t:F_t(U)<r\}\). The version defined with \(F_t(U)\le r\) has the same conclusions. This uses distance to the closure of the range, not a path continuity convention. In the strict inequality case all points of \(\bar U\) have actually been approached to distance \(<r\) by time \(t\), and conversely compactness makes this approximation uniform whenever it holds at every point. The quantities are measurable: distance to the range is the infimum over a dense countable set of time labels and the terminal point, using right continuity, and is a continuous function of \(y\). Thus the supremum can use a fixed countable dense subset of \(\bar U\); the monotone time threshold can use rational times.

Let \(b_r\) be the large solution of \(b_r-d\log b_r=d\log(1/r)+\log(V\Lambda)\). Then
\[
 \frac{\kappa_r}{V} C_r(M)-b_r\ \Longrightarrow\ G,\qquad
 \mathbb P(G\le x)=e^{-e^{-x}},
 \tag{1}
\]
uniformly over starting points, with convergence of every fixed finite absolute moment. For pairwise disjoint Borel regions \(U_i\) of positive volume \(V_i\) and null boundaries, their centered cover times jointly converge with distribution function
\[
 \exp\left(-\sum_i(V_i/V)e^{-x_i}\right).
 \tag{2}
\]
In particular the full-volume expectation and variance have the same Gumbel corrections as in the Brownian result.

This is a nonlocal companion to the [Brownian result for Dembo's Open Problem 10](dembo-brownian-continuum-cover-time-gumbel.md) and its [spatial companion](dembo-brownian-continuum-cover-spatial-extremes.md). [Dembo's 2005 lectures, §1.4](https://link.springer.com/chapter/10.1007/11429579_1) mention transient symmetric stable analogues of late-point results, not these cover fluctuations. The \(d\ge3\) Brownian first-order law of [Dembo–Peres–Rosen (2003)](https://www.math.csi.cuny.edu/~rosen/69-bm-compact.pdf) and the separate planar Brownian randomly shifted limit of [Dembo–Rosen–Zeitouni (2026)](https://arxiv.org/abs/2610.03555) concern continuous paths, not the subordinate paths here. There is no claim at the critical or recurrent indices \(d\le\alpha\).

## 1. Small-target capacity and killed spectral estimates

Write \(\bar f=V^{-1}\int f\,dv\), and \(\mathcal E(f)=\langle f,Af\rangle\) with form domain \(H^{\alpha/2}(M)\). This is a regular symmetric Markov Dirichlet form (subordination of the Brownian form), with positive gap \(g_*\) on mean-zero functions. Its mean-zero Green kernel has the representation
\[
 G(x,y)=\frac{1}{\Gamma(\alpha/2)}
        \int_0^\infty \bigl(p_s^{B}(x,y)-V^{-1}\bigr)
                              s^{\alpha/2-1}\,ds .
\]
This follows either from the spectral theorem or by integrating the subordinator's laws, whose potential measure has the indicated density by Laplace transform. For \(a=\operatorname{dist}(x,y)\), the small-time Brownian heat parametrix in a fixed uniform normal neighborhood has leading coefficient \(1+O(a^2)\) in front of \((4\pi s)^{-d/2}e^{-a^2/(4s)}\), with a relative \(O(s)\) local correction and exponentially small off-neighborhood remainder. Integration gives, for any fixed \(0<\eta<\min(2,\beta)\),
\[
 G(x,y)=c_{d,\alpha}a^{-\beta}\bigl(1+O(a^\eta)\bigr),\qquad
 |G(x,y)|\le C(1+a^{-\beta}).                                      \tag{3}
\]
Indeed the \(O(s)\) contribution through time one is \(O(1)\), \(O(1+|\log a|)\), or \(O(1+a^{2-\beta})\) as \(\beta<2,\beta=2,\beta>2\), respectively. The tail has exponential heat mixing and is bounded, and the leading integral on \((0,\infty)\) evaluates to the stated Riesz coefficient.

For \(K\) a union of a bounded number of closed balls with comparable radii \(r\), let
\[
 C_M(K)=\inf\{\mathcal E(v):\bar v=0,\ v\ge1\ \text{q.e. on }K\}.
\]
It is reciprocal to the minimum probability energy of the kernel \(G\). Here are the details that carry over to the nonlocal form. The mean-zero form norm is complete; the closed quasi-everywhere obstacle admits a cutoff competitor. Clip a minimizer above at one by the Markov contraction, then subtract its mean and divide by one minus that mean. Energy cannot increase, and uniqueness forces \(v=1\) q.e. on \(K\). For any smooth \(f\ge0\) on \(K\), \(f-\bar f+\bar f v\) is a feasible one-sided variation. Consequently \(\mathcal E(v,f)+C_M(K)\bar f\) is a positive distribution, hence a measure \(e\) supported on \(K\) of mass \(C_M(K)\), and \(v=G(e-C_M(K)dv/V)\). For a probability \(\nu\) of finite \(G\)-energy, integration of \(\|P_{t/2}^*\nu\|_2^2-1/V\) gives the energy of the potential of \(\nu-dv/V\) by Tonelli on the positive-time squared eigenfunction terms. This finite-energy measure acts continuously on the form domain and charges no polar sets, so \(\int v\,d\nu=1\). Energy Cauchy–Schwarz gives the reciprocal inequality, attained by \(e/C_M(K)\). The same spectral calculation can be justified by first smoothing the measures; the short-time kernel term is nonnegative before subtracting the finite constant and the positive-time smoothing does not affect the limit.

Killing on \(K\) uses the part form on \(M\setminus K\), i.e. functions vanishing q.e. on \(K\); this regular-form statement does not require smooth intersections of the ball boundaries. Compact embedding of \(H^{\alpha/2}\) in \(L^2\) gives the discrete killed spectrum. The test \(1-v\), ambient Poincaré, and the obstacle inequality applied to a killed ground state give
\[
 \frac{C_M(K)/V}{1+C_M(K)/(Vg_*)}\le\lambda_K\le C_M(K)/V,
 \qquad \lambda_{2,K}\ge g_* .
\]
The second inequality is min–max. These are form arguments and require no locality.

Consider a bounded number of groups of centers, diameter \(O(D)\) each and intergroup separation \(D\), with \(D/r\to\infty\), \(D\to0\). Let \(\widetilde K_i\) be the unions of Euclidean balls of the same radii, centered at the normal-coordinate images in each group. The normal-chart distance distortion is \(1+O(D^2)\), and the geodesic balls sit between coordinate balls with this relative radius error. The Riesz capacity with kernel \(c_{d,\alpha}|x-y|^{-\beta}\) is strongly subadditive: the double-integral Dirichlet energies of maximum and minimum sum to at most the sum of the two original energies, by the pointwise inequality for squared differences. Thus bracketing all the ball radii changes capacity by at most the sum of the single-ball increments, \(O(D^2r^\beta)\). Within a chart compare energies by (3), and bound the cross-group Green terms by \(O(D^{-\beta})\). Minimizing \(\sum_i s_i^2/\operatorname{Cap}(\widetilde K_i)\) over probability masses \(s_i\) gives the reciprocal of the capacity sum. Therefore
\[
 V\lambda_K=\Big(\sum_i \operatorname{Cap}(\widetilde K_i)\Big)
     \bigl(1+O(D^\eta+(r/D)^\beta+r^\beta)\bigr).                    \tag{4}
\]
For a single ball the chart may be chosen at scale \(r\); there is no cross-group term. Taking \(D=r(\log(1/r))^J\) makes the exponent error at cover times smaller than any prescribed inverse logarithmic power by choosing \(J\) sufficiently large.

For the survival prefactor, the ambient time-one stable heat kernel is uniformly bounded: subordinate the Brownian heat bound and use the finite negative moments of \(S_1\), obtained by integrating its Laplace transform against \(u^{d/2-1}\). The stopped kernel is dominated by that ambient kernel, pointwise for all starts. The ground state \(\phi\ge0\), normalized in \(L^2(dv)\), satisfies \(\|\phi-\bar\phi\|_2=O(r^{\beta/2})\) and \(\bar\phi=V^{-1/2}(1+O(r^\beta))\) by the gap. A start at distance at least \(r^{1/2}\) from every center has hitting probability by time one \(O(r^{\beta/2})\). In fact after a hit on an \(r\)-scale ball, the expected occupation of its double-radius ball for time \(c r^\alpha\) is at least \(c' r^\alpha\): with uniformly positive probability the subordinator advance is below \(c_0r^2\) and the fresh Brownian motion stays within radius \(r/2\) over that interval. Stable scaling permits choosing \(c\) small, and the Brownian short stay is uniform on the closed manifold. The pre-hit occupation until time two is at most \(C r^d a^{-\beta}\) from starting distance \(a\ge r^{1/2}\). For this last bound, the integrated stable heat kernel up to time two is \(G\) plus a bounded correction, since the positive-time ambient mixing tail from time two is uniformly exponentially bounded by the gap and time-one smoothing. Apply strong Markov at the closed-set hit and divide by \(r^\alpha\). For a closed hit the càdlàg right continuity ensures its position is in the target.

Apply the pointwise time-one killed operator to \(\phi-\bar\phi\), as in the Brownian proof. The result is a ground-state survival coefficient \(1+O(r^{\beta/2})\) at the stated distant starts and a uniformly bounded nonnegative coefficient at all starts, with additive \(O(e^{-g_*(t-1)})\) spectral error at time \(t\ge1\). All statements are uniform for the bounded target families. Only the standard a.e. part-form identification is needed: composing with the actual time-one killed transition extends the estimates to every starting point by ambient density domination. Markov composition across finitely many distinct deadlines with differences of order \(r^{-\beta}\) gives the same multitime ground-state product as in the spatial companion, by these same estimates and (4).

## 2. First variation of Riesz capacity at a ball, uniformly for Lipschitz displacements

For bounded Lipschitz \(f\) on the sphere and small real \(\epsilon\), let \(B_{\epsilon,f}\) have radial function \(1+\epsilon f\). Then
\[
 \operatorname{Cap}(B_{\epsilon,f})
   =\kappa_1\left(1+\epsilon\beta\int f\,d\sigma+O(\epsilon^2)\right),       \tag{5}
\]
uniformly on fixed bounded Lipschitz classes. Normalize \(\sigma\) to probability. This is a direct energy calculation, allowing the piecewise-linear maxima of angular functions needed below; smooth shape-derivative theorems alone would not give the needed uniformity.

Let \(\Phi_\epsilon(x)=x+\epsilon X_f(x)\), where \(X_f(r\theta)=\chi(r)f(\theta)\theta\), \(\chi\) compactly supported away from zero and equal to one near one. For small \(\epsilon\) this is a global bi-Lipschitz radial map taking the unit ball onto \(B_{\epsilon,f}\). The Riesz energy capacity is the minimum over the homogeneous form space \(\dot H^{\alpha/2}(\mathbb R^d)\) of the double-integral energy
\(c\iint |w(x)-w(y)|^2|x-y|^{-d-\alpha}\,dx\,dy\) subject to \(w=1\) q.e. on the target. Equality rather than \(\ge1\) follows by clipping. The space embeds in \(L^{2d/(d-\alpha)}\); the usual capacitary projection is well defined, and this capacity is reciprocal to the minimum potential energy above. After pulling back, the relative coefficient in the double integral is
\[
 J_{\Phi_\epsilon}(x)J_{\Phi_\epsilon}(y)
       \left(\frac{|x-y|}{|\Phi_\epsilon(x)-\Phi_\epsilon(y)|}\right)^{d+\alpha}
 =1+\epsilon\left[
 \operatorname{div}X_f(x)+\operatorname{div}X_f(y)
 -(d+\alpha)\frac{(X_f(x)-X_f(y))\cdot(x-y)}{|x-y|^2}\right]+O(\epsilon^2).
\]
The remainder is uniform a.e. because \(|X_f(x)-X_f(y)|\le C|x-y|\) and the Jacobians have uniform Taylor remainder. In particular pulling back preserves the capacity-zero class. The pulled-back minimizers now lie in the same closed affine obstacle space. Subtract the minimizing equations tested with their difference to get energy-norm difference \(O(|\epsilon|)\) using uniform coercivity. By orthogonality, evaluating the pulled-back energy at the original minimizer differs from the true minimum by \(O(\epsilon^2)\).

The first-variation functional \(D(f)\) is therefore linear and rotation invariant. It is also sup-norm continuous on Lipschitz inputs with no Lipschitz-norm cost: compare the radial domains for \(f\) and \(g\pm\|f-g\|_\infty\), apply monotonicity and take the one-sided derivative at zero. This gives \(|D(f)-D(g)|\le D(1)\|f-g\|_\infty\). By dilation \(D(1)=\beta\kappa_1\). Extension to continuous inputs and rotation-average convergence in the supremum norm therefore give (5). The same reasoning in dimension one uses the two directions and reflection invariance.

A pair of equal \(r\)-balls at separation \(s\) has capacity greater than a single one by at least \(c r^\beta\min(s/r,1)\). For small \(s/r\), their union radial displacement to first order is \((s/r)(\theta\cdot e)_+\) and (5) applies with uniform second-order error. For larger separations place a fixed relative subball of the second ball at distance bounded positively in units of \(r\) from the first. Its equilibrium probability has cross energy with the first probability strictly below the latter's self-energy by a uniform fraction: the equilibrium potential, normalized to be at most one by the Markov clipping, is radial and strictly decreasing outside the ball by differentiation of its radial Riesz kernel integral. Mix a sufficiently small fixed fraction of the subball probability into the first's equilibrium probability to lower probability energy by a uniform relative amount.

## 3. Cover and spatial limits

For clarity, the following gives the transfer of the Brownian counting proof to the nonlocal setting. At \(u=\kappa_r t/V=b_r+x\), with a finite family of fixed offsets \(ry/u\) around a center \(z\), a union of balls of radius \(r(1-\zeta/u)\) about the center and offsets has first-order radial displacement \(u^{-1}(\max(0,\max_y y\cdot\theta)-\zeta)\) by the elementary Euclidean ball calculation. Equations (4) and (5) show that, conditioned on the center remaining vacant, the probability of joint vacancy at the other offsets tends to
\[
 \exp\left[-\beta\int\max(0,\max_y y\cdot\theta)\,d\sigma\right].
\]
The limit is the membership probability in the zero cell of a stationary isotropic hyperplane process with oriented intensity \(\beta\,\sigma(d\theta)\,da\), \(a>0\). Its cell intensity is precisely \(\Lambda\): use signed offsets, intensity \(\beta/2\), and the offset-to-vertex determinant; exactly one cell has a given generic vertex as its minimum for a fixed generic linear functional. This argument includes \(d=1\), where the planes are Poisson points.

Use lattice charts of mesh \(cr/u\), omitting negligible boundary and starting strips for factorial moments. A representative is a vacant grid point with no preceding vacant point within distance \(r\), so distinct representatives are farther than \(r\). For separated tuples (distance \(>D\)), (4) factors the vacancy exponents, and finite inclusion–exclusion with the displayed cell law gives the product of the local least-grid-point probabilities. The omitted offsets beyond a fixed lattice distance have a summable \(O(e^{-c' u s/r})\) conditional upper bound from the two-ball increment, where \(s\le r\) is their physical distance. For a near tuple, group its \(k\) sites by adjacency at distance \(D\). If it has \(q<k\) groups and no pair closer than \(r\), a nontrivial group contributes at least \((1+\delta)\) single-ball capacities, by the same increment. Hence the \(O(h^{-dq}(D/h+1)^{d(k-q)})\) such tuples, \(h=cr/u\), have negligible total weight since \(h^{-d}e^{-u}=O(1)\), \(D/h\) is polynomial in the logarithm, and the extra \(e^{-\delta u}\) dominates it. These are exactly the estimates yielding a Poisson limit of representatives in the Brownian proof, with \(\beta,\kappa_r\) as here. The local least-point probability in the zero cell, divided by its lattice-cell volume, tends to \(\Lambda\) as \(c\downarrow0\): match the least point of each cell hit by a uniformly shifted grid to the unique minimizing vertex, and every bounded cell with interior is eventually hit. The manifold volume Jacobian then gives aggregate mean \(e^{-x+\beta\zeta}\), or \(\sum_i(V_i/V)e^{-x_i+\beta\zeta}\) at multiple deadlines by the multitime composition in §1. For near mixed tuples both regions' interior strips are disjoint at distance \(>r\), and the earliest deadline bounds their joint vacancies.

Use actual single-ball hits (closed balls) for this count. If distance to the range is strictly below \(r\) everywhere on a compact target region, its inner grid is hit at closed radius \(r\) by that deadline. Conversely, hit all an outer covering mesh at radius \(r-C_0h-h\) and the distance to the range is strictly below \(r\) everywhere, where \(C_0h\) is the mesh's covering distance. The two Poisson zero-count bounds squeeze the CDF by \(c\downarrow0\). The same argument for a closed-distance convention uses slightly enlarged radius on the necessary side; an \(o(r/u)\) enlargement costs \(o(1)\) in the clock. An event stated with the infimum cover time rather than with coverage at the precise time \(t\) is squeezed by deterministic times \(t\pm o(V/\kappa_r)\) (or fixed arbitrarily small changes to \(x\) followed by continuity of the limit). For regional boundaries use inner grids in \(U_i\), outer grids of \(\bar U_i\), and discard the \(o(1)\) fraction near boundaries, exactly as in the Brownian spatial proof. This handles the jumps without identifying actual path values and left limits at the microscopic equality scale.

For moments use mesh \(h=r/b_r\). A singleton upper survival bound with radius \(r-O(h)\) gives right tail \(Ce^{-s/2}\) at normalized clock \(b_r+s\), \(s\ge0\), by a union bound. On the left at clock \(b_r-s\in[b_r/2,b_r]\), the count \(N\) of vacant sites away from the start has mean comparable to \(e^s\). Pairs at distance at least \(D\) factor to relative error \(O((\log(1/r))^{-B})\) for arbitrary \(B\) by (4) and the uniform prefactor. Closer pair weights sum to \(O(\mathbb EN)\) by the same two-ball increment and mesh summation. Thus the left tail is bounded by \(Ce^{-s}+C_B(\log(1/r))^{-B}\); for deeper left tails up to \(b_r\) use monotonicity at \(b_r/2\), and beyond \(b_r\) the nonnegative-time constraint. Integrating gives uniform integrability of each fixed absolute centered moment. The strict mesh and time sandwich just given applies to these estimates as well.
