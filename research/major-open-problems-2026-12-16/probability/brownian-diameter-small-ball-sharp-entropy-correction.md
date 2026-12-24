# The small-diameter Brownian probability has a sharp stretched-exponential correction

**Theorem.** Fix \(d\ge2\). Let \(D\) be the Euclidean diameter of the trace of standard Brownian motion on \([0,1]\) in \(\mathbb R^d\), starting at zero, or of a standard Brownian bridge from zero to zero on that interval. Let \(\lambda_0\) be the lowest Dirichlet eigenvalue of \(-\tfrac12\Delta\) in the ball of radius \(R=1/2\). Thus \(\lambda_0=2j_{d/2-1,1}^2\). For positive constants \(c_d,C_d\) and all sufficiently small \(\varepsilon>0\),
\[
 c_d\varepsilon^{-2(d-1)/(d+1)}
 \ \le\
 \log\Pr(D\le\varepsilon)+\lambda_0\varepsilon^{-2}
 \ \le\
 C_d\varepsilon^{-2(d-1)/(d+1)}. \tag{1}
\]
In particular no polynomial prefactor multiplying the leading confinement exponential can give this probability. The statement gives the sharp order of the logarithmic correction, not its leading constant. Dimension one is not asserted.

**Prior and scope.** The inputs on the upper side are [Bronshtein's Hausdorff entropy theorem (1976)](https://www.mathnet.ru/eng/smj4021), the isodiametric and Faber–Krahn inequalities, and elementary killed-heat estimates. The leading confinement rate follows from the same classical ideas; the new ingredient is a matching probability gain from a packing of distinct constant-width containers using a uniform quadratic eigenvalue upper bound and a linear intersection penalty. Targeted searches for the Brownian diameter/range small-ball and confinement subleading asymptotics did not locate this correction. [McRedmond–Xu](https://arxiv.org/abs/1707.03725) concern the mean diameter, not this small-tail result. This is the opposite tail from the companion extreme-diameter endpoint law.

## 1. Time scaling and the entropy upper bound

Use scaling to work at diameter one and time \(T=\varepsilon^{-2}\), with the appropriate Brownian motion or duration-\(T\) bridge. Let \(K\) be the convex hull of the trace. It contains the start zero and its diameter equals the trace diameter: taking arbitrary convex combinations twice and using the triangle inequality cannot increase the largest pair distance. On the diameter-one event \(K\subset\overline B(0,1)\).

Write \(\lambda(U)\) for the Dirichlet bottom of \(-\Delta/2\) in a bounded open \(U\), and \(p_t^U\) for its killed kernel. For \(T\ge3\), \(U\subset B(0,2)\) and \(0\in U\), domination by the free heat kernel at time one and the \(L^2\) norm of the killed semigroup give
\[
 \Pr_0(\tau_U>T)\le C_d e^{-(T-1)\lambda(U)},\qquad
 p_T^U(0,0)\le C_d e^{-(T-2)\lambda(U)}. \tag{2}
\]
The first bound pairs \(p_1^U(0,\cdot)\) with the semigroup applied to \(\mathbf1_U\), the second pairs two copies of \(p_1^U(0,\cdot)\). For the bridge the staying probability is \(p_T^U(0,0)/p_T(0,0)\), adding only the factor \((2\pi T)^{d/2}\) to (2).

Bronshtein gives a Hausdorff \(\eta\)-net of cardinality at most \(\exp(C_d\eta^{-(d-1)/2})\) for the anchored compact convex sets of diameter at most one inside \(\overline B(0,1)\). One may obtain centers in this same subclass by picking one member for each nonempty cell of a net at half the radius. Lower-dimensional sets are allowed, or obtained by closure. Every covered trace is contained in the open parallel enlargement \(U_i=K_i+2\eta B(0,1)\) of some net center \(K_i\): its hull lies in \(K_i+\eta\overline B(0,1)\). Each \(U_i\) has diameter at most \(1+4\eta\). The isodiametric inequality and Faber–Krahn yield \(\lambda(U_i)\ge \lambda_0/(1+4\eta)^2\ge\lambda_0-C_d\eta\). A union bound using (2) therefore gives
\[
 \log\Pr(D_{[0,T]}\le1)\le-\lambda_0T+
       C_d\big(T\eta+\eta^{-(d-1)/2}+\log T\big).
\]
Set \(\eta=T^{-2/(d+1)}\) for the upper half of (1).

## 2. Diameter-one containers with small individual eigenvalue cost

Let \(\theta>0\) be small. Pack \(N\) pairwise disjoint spherical caps of radius \(\theta\) with centers in a single fixed small spherical cap, so that their antipodes are disjoint from them and from one another. A maximal separated packing gives \(c_N\theta^{-(d-1)}\le N\le C_N\theta^{-(d-1)}\) with positive dimensional constants \(c_N,C_N\). On the cap at \(u_i\) take a nonnegative smooth bump \(\psi_i\), equal to one on a fixed proportion concentric subcap and zero outside the cap, with spherical \(C^j\) bounds \(C_d\theta^{-j}\) for \(j=0,1,2\). A fixed smooth radial cutoff in the local spherical charts gives these bounds.

For a small constant \(a>0\), independent of \(\theta,T\), and \(\sigma\in\{-1,1\}^N\), define
\[
 h_\sigma(u)=R+p_\sigma(u),\qquad
 p_\sigma(u)=a\theta^2\sum_i\sigma_i\,[\psi_i(u)-\psi_i(-u)] .
\]
The supports are disjoint. The spherical support Hessian \(\nabla_S^2 h_\sigma+h_\sigma I\) is positive definite uniformly for sufficiently small \(a\). Thus \(h_\sigma\) is the support function of a smooth strictly convex body \(K_\sigma\) (equivalently its degree-one extension has positive transverse Hessian). The odd perturbation gives constant width \(2R=1\), hence diameter one. Also \(B_{R-a\theta^2}\subset K_\sigma\subset B_{R+a\theta^2}\), with inclusion of closed balls in this display. In what follows \(\lambda(K_\sigma)\) means the Dirichlet eigenvalue of its interior.

Let \(\rho_\sigma\) be the radial function. The following bounds are uniform:
\[
 0\le h_\sigma-\rho_\sigma\le C_d a^2\theta^2,\qquad
 |\nabla_S\rho_\sigma|\le C_da\theta,\qquad
 \left|\int_{S^{d-1}}(\rho_\sigma-R)\right|\le C_da^2\theta^2. \tag{3}
\]
Indeed \(\rho(u)=\inf_{u\cdot v>0}h(v)/(u\cdot v)\). Its minimizing \(v\) has \(u\cdot v\ge(R-a\theta^2)/(R+a\theta^2)\ge1/2\). Writing \(L=\|\nabla_Sh\|_\infty\le C_da\theta\) and \(\alpha=\arccos(u\cdot v)\), the numerator \(h(v)-h(u)\cos\alpha\) is bounded below by \(-L\alpha+c\alpha^2\ge-CL^2\); this also proves the first bound using \(v=u\) for the other direction. At the radial boundary point the support parametrization is \(\rho(u)u=h(v)v+\nabla_Sh(v)\), so the angle of \(u,v\) has tangent at most \(CL\). Differentiating the radial graph and dotting with \(v\) gives \(|\nabla_S\rho|\le C L\). The integral bound now follows from oddness of \(p_\sigma\).

Use the radial ball ground state as a trial function, writing it as \(g(|x|/R)\) with \(g(1)=0\). On the container use \(g(|x|/\rho_\sigma(x/|x|))\). It belongs to \(H_0^1\): near zero the smooth radial ball ground state has bounded derivative vanishing at zero, the radial factors are uniformly Lipschitz on the sphere, and the trace vanishes on the smooth boundary. Direct polar integration of the Rayleigh quotient gives
\[
 \lambda(K_\sigma)\le \lambda_0 R^2
 \frac{\int_{S^{d-1}}\rho_\sigma^{d-2}
                 (1+|\nabla_S\log\rho_\sigma|^2)}
      {\int_{S^{d-1}}\rho_\sigma^d}
 \ \le\ \lambda_0+C_1a^2\theta^2. \tag{4}
\]
The quotient of the integrals of \(g'^2 u^{d-1}\) and \(g^2u^{d-1}\), with the factor \(1/2\), is \(\lambda_0 R^2\). For the final bound, the power expansions about \(R\) have first-order integrals controlled by (3), quadratic remainders \(O_d(a^2\theta^4)\), and the gradient term \(O_d(a^2\theta^2)\).

## 3. Pairwise overlap and the survival lower bound

Take a binary code \(\mathcal C\) of cardinality \(\lfloor e^{\gamma N}\rfloor\) and minimum Hamming distance at least \(N/4\), for a sufficiently small fixed \(\gamma>0\). Greedily deleting balls of Hamming radius \(N/4\) proves existence, since their cardinalities are at most \(\exp((H(1/4)+o(1))N)\) with \(H(1/4)<\log2\). On the core subcap of an index where \(\sigma\ne\sigma'\), the two support radii differ by \(2a\theta^2\), and their radial radii differ by at least \(a\theta^2\) by (3) after restricting \(a\) further. Polar integration of this radial difference, on at least \(N/4\) disjoint cores each of area \(\ge c_d\theta^{d-1}\), yields
\[
 |K_\sigma\triangle K_{\sigma'}|\ge c_d a\theta^2 .
\]
Since each body has diameter one, its volume is at most \(|B_R|\). Consequently their intersection has volume at most \(|B_R|- c'_d a\theta^2\). Faber–Krahn, with its volume exponent \(-2/d\), gives
\[
 \lambda(K_\sigma^\circ\cap K_{\sigma'}^\circ)\ge\lambda_0+c_1a\theta^2 \tag{5}
\]
for a fixed \(c_1>0\), uniformly in distinct codewords. The entire common ball \(B_{R-a\theta^2}\) is included, so all the corresponding eigenvalues (also for the intersections) are bounded above by a dimensional constant.

The individual lower bound has a uniform positive prefactor. For any such \(K_\sigma^\circ=U\), normalize its positive first eigenfunction \(\phi_U\) in \(L^2\). Applying its eigenfunction identity at time one and the free-kernel \(L^2\) bound gives \(\|\phi_U\|_\infty\le C_d\), since \(\lambda(U)\) is uniformly bounded above. For some fixed \(\delta>0\) small, uniformly in small \(\theta\) the shell \(B_{R+a\theta^2}\setminus B_{R-\delta}\) has volume so small that \(B_{R-\delta}\) contains at least half the \(L^2\) mass of \(\phi_U\). On that inner ball the kernel at time one from zero is bounded below by a dimensional positive constant, by comparison with the kernel in the common larger ball \(B_{R-\delta/2}\). The eigenfunction identity then gives \(\phi_U(0)\ge c_d\), since \(\int_{B_{R-\delta}}\phi_U\ge1/(2\|\phi_U\|_\infty)\). For motion, \(\mathbf1_U\ge\phi_U/\|\phi_U\|_\infty\) implies a survival lower bound \(c_d e^{-\lambda(U)T}\). For the bridge, the nonnegative diagonal spectral expansion gives \(p_T^U(0,0)\ge \phi_U(0)^2 e^{-\lambda(U)T}\). The bridge division by \(p_T(0,0)\) is a common factor of order \(T^{d/2}\) in all individual and pair terms and can be omitted until the end.

Every survival event in one container implies diameter at most one. By (2), (4), (5), the sum over the individuals minus the sum over pairs, with the bridge's common factor omitted if needed, is bounded below by
\[
 c_d|\mathcal C|e^{-\lambda_0T-C_1a^2T\theta^2}
 -C_d|\mathcal C|^2e^{-\lambda_0T-c_1aT\theta^2}.
 \tag{6}
\]
The loss of one or two units of time from the pair upper bounds is absorbed using the common uniform eigenvalue upper bound.

To fix the constants in the parameter choice, first choose \(L>0\) large enough that \(c_1L/2>2\gamma C_N\), then choose \(a\) sufficiently small that \(C_1a\le c_1/2\) and \(C_1aL<\gamma c_N/4\), as well as the earlier absolute smallness constraints. Set \(\theta=(L/(aT))^{1/(d+1)}\). Then \(aT\theta^2=L\theta^{-(d-1)}\) and the ratio of the second term of (6) to the first tends to zero exponentially in \(\theta^{-(d-1)}\). At the same time the logarithm of the first term plus \(\lambda_0T\) is at least \(c_d\theta^{-(d-1)}\), by the code's lower size bound. This proves the lower half of (1) for both models, after rescaling.