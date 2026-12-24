# Sharp large-dimensional Hölder exponent of the cube’s capacitary potential

Let \(U_n\) be the Newtonian capacitary potential of \([0,1]^n\), extended by 1 on the cube, for \(n\ge3\). Let \(\alpha_n\) be its optimal global Hölder exponent in \((0,1]\). [Maz’ya, *Seventy Five (Thousand) Unsolved Problems in Analysis and Partial Differential Equations* (2018), §5.7, Problem 28, p. 17](https://link.springer.com/content/pdf/10.1007%2Fs00020-018-2460-8.pdf#page=17) asks to describe the asymptotics of this exponent as dimension grows. The endpoint of the optimum is attained, and
\[
\boxed{\quad \alpha_n\sim H\,n^2 2^{-n}\quad (n\longrightarrow\infty).\quad}
\tag{1}
\]
The constant \(H\) is given by the explicit Brownian–Poisson formula below, in particular
\[
                 \frac1{2\pi^2}\ \le H\ \le\ \frac{2e^2}{\pi^2}.
\tag{2}
\]
No elementary closed form for \(H\) is asserted.

**Relation to exact prior.** [Humbert–Raschel, *On the first hitting time of a high-dimensional orthant*, arXiv:2411.17023v1 (2024), Theorem 1, pp. 2–3](https://arxiv.org/pdf/2411.17023#page=2) study this same exterior spherical orthant (reflection switches their negative orthant to the positive one here). They already prove the exponential rate and the bounds \(c\,n2^{-n}\le\lambda_1\le C\,n^3 2^{-n}\) for its first spherical Dirichlet eigenvalue. Their Brownian tail exponent \(p_n\), with decay power \(t^{-p_n/2}\), is the homogeneous degree \(\alpha_n\) here; equivalently, their bounds give \(c\,2^{-n}\le\alpha_n\le C n^2 2^{-n}\). The result below is the matching lower polynomial order and the exact asymptotic constant: \(\lambda_1\sim H n^3 2^{-n}\). It does not re-claim the prior exponential rate or upper order.

For \(L>0\), let \(\mathsf W_L\) be the law on \(C([0,L],\mathbb R)\) of a Brownian motion started at zero with variance \(2s\) at time \(s\), and let \(\Pi_L\) be the finite Poisson point process of \((y,w)\in\mathbb R\times C([0,L],\mathbb R)\) with intensity
\[
 \sqrt{\frac{2}{\pi}}\,
  {\bf1}_{\{-\max w\le y<-\min w\}}\,dy\,\mathsf W_L(dw).
\]
The total intensity is finite by the integrability of the Brownian range. Define
\[
 G(L)=\exp\!\left(\frac{2\sqrt2}{\pi}\sqrt L\right)
 \Pr\{\exists s\in[0,L]: y+w(s)\ge0\text{ for all }(y,w)\in\Pi_L\},
 \qquad H=\inf_{L>0}\frac{G(L)}L.
\tag{3}
\]
This infimum equals \(\lim_{L\to\infty}G(L)/L\). The proof does not rely on postulating a Poisson process for the original rare hit times.

## 1. The exact global exponent is the positive exterior-orthant degree

Write \(K=[0,\infty)^n\), \(D=(\mathbb R^n\setminus K)\cap S^{n-1}\), and denote the first Dirichlet spherical eigenvalue on \(D\) by \(\lambda_1\). Its first homogeneous harmonic degree is the positive solution \(\alpha(\alpha+n-2)=\lambda_1\). We have \(0<\alpha<1\): \(D\) is connected, its complement has positive area, and a hemisphere is properly contained in \(D\). The hemisphere’s first eigenfunction, extended by zero to \(D\), cannot minimize the Rayleigh quotient on \(D\), since it vanishes on a nonempty open subset and the first eigenfunction of connected \(D\) is positive. This gives \(\lambda_1<n-1\).

At a vertex translated to zero the exterior is exactly the cone over \(D\) inside a sufficiently small ball. There \(u=1-U_n\) is nonnegative, bounded, harmonic in the exterior, and zero continuously on the cube. Continuity here is the usual exterior cone boundary regularity, and the capacitary variational definition gives finite local Dirichlet energy. Let \(\varphi_j\) be an orthonormal basis of Dirichlet eigenfunctions on \(D\) and let \(\alpha_j>0\) be their degrees. For any fixed admissible small sphere \(R\), separation of variables gives
\[
 \langle u(r,\cdot),\varphi_j\rangle
 =(r/R)^{\alpha_j}\langle u(R,\cdot),\varphi_j\rangle,\qquad 0<r<R.
\tag{4}
\]
Indeed testing the harmonic equation against a radial test times \(\varphi_j\) gives the scalar Euler ODE; the other power \(r^{-(n-2)-\alpha_j}\) is excluded by boundedness at the vertex. Dirichlet traces permit these tests by the \(H^1_0(D)\) approximation, and the spectral basis exists by compactness of the Sobolev embedding on the sphere after zero extension. The first coefficient \(\langle u(R,\cdot),\varphi_1\rangle\) is positive, because both functions are positive in the exterior link. Thus no exponent \(>\alpha\) is possible even at this vertex.

Parseval in (4), with \(u\) extended by zero across the cube, gives \(\int_{B_{2r}}u^2=O(r^{n+2\alpha})\). This extension is subharmonic locally: on any ball its harmonic extension from the boundary dominates it by the maximum principle on the exterior pieces and by nonnegativity on the cube. The mean-value inequality and Cauchy–Schwarz give \(\sup_{B_r}u=O(r^\alpha)\). The constants can depend on the fixed dimension. To get the same exponent globally rather than merely at the original vertices, let \(p\) be a nearest point of the cube to \(x\) outside it. For each coordinate at \(p\) there is an inward direction with available length at least \(1/2\). Thus a reflected translate of the half-sized cube is contained in the original cube and has \(p\) as a vertex. Monotonicity of capacitary potentials, then scaling and the just-proved vertex bound on this smaller cube, give
\[
              0\le u(x)\le C_n\,\operatorname{dist}(x,[0,1]^n)^\alpha .
\]
This remains valid for distances outside a small fixed range by boundedness. If two points have separation at least half the distance of the first to the cube, this growth bound gives their Hölder estimate. Otherwise the segment is exterior, and the interior gradient estimate on balls of radius comparable to the distance gives the same estimate, since \(d^{\alpha-1}|x-y|\le |x-y|^\alpha\) when \(d\ge|x-y|\). Thus \(\alpha_n=\alpha\) at the global endpoint.

## 2. OU realization and the rare-event spectral clock

Let \(X\) be stationary Ornstein–Uhlenbeck diffusion on \(\mathbb R^n\) with generator \(\Delta-x\cdot\nabla\) and invariant standard Gaussian \(\gamma_n\); its component covariances are \(e^{-|t-s|}\). Let \(\tau\) be the first hit of the closed orthant \(K\), including time zero, and put \(p_n(t)=\Pr_{\gamma_n}(\tau\le t)\).

The killed OU bottom is exactly \(\alpha_n\). Its positive eigenfunction on \(E=\mathbb R^n\setminus K\) is \(v(r\theta)=c r^{\alpha_n}\varphi_1(\theta)\), with \(c\) chosen so that its zero extension has Gaussian \(L^2\)-norm 1. The function is in Gaussian \(H^1_0(E)\) by cutoff at zero and infinity and \(H^1_0(D)\) approximation on the sphere. The cutoff error at zero is \(O(r^{n+2\alpha_n-2})\). The function is harmonic in \(E\) and satisfies \((\Delta-x\cdot\nabla)v=-\alpha_n v\), since the drift is the radial Euler derivative. The identity
\[
 \int_E |\nabla f|^2\,d\gamma_n-\alpha_n\int_E f^2\,d\gamma_n
     =\int_E v^2|\nabla(f/v)|^2\,d\gamma_n\qquad(f\in C_c^\infty(E))
\]
follows by integration by parts, proving the bottom assertion. Use the usual Dirichlet (first-exit killed) realization of the diffusion on \(E\), so that its self-adjoint semigroup \(P_t^E\) satisfies \(1-p_n(t)=\langle {\bf1}_E,P_t^E{\bf1}_E\rangle\).

For \(a=\int v\,d\gamma_n\), Gaussian Poincaré gives \(1-a^2\le\alpha_n\). The semigroup norm is \(e^{-t\alpha_n}\), and the spectral contribution of the normalized eigenfunction \(v\) alone is \(a^2 e^{-t\alpha_n}\). All other contributions in the diagonal matrix element are nonnegative because \(P_t^E\) is positive as a self-adjoint operator. Consequently, for every \(t\ge0\),
\[
              0\le p_n(t)-(1-e^{-t\alpha_n})\le\alpha_n .
\tag{5}
\]
The survival conditioning or the time horizon is not used in the Poincaré estimate.

## 3. The fixed microscopic block has an exact limit

For each \(L>0\) the following limit is exact:
\[
                2^n p_n(L/n^2)\ \longrightarrow\ G(L).
\tag{6}
\]
To prove it, in one coordinate the OU sign is the sign of \(X(0)+B_{e^{2t}-1}\) with a standard Brownian motion \(B\) independent of \(X(0)\). This follows from the explicit solution of the stochastic differential equation, or its usual deterministic Brownian time change. The time changes are identical in all coordinates. Brownian scaling and reparametrization therefore make the simultaneous sign event on \([0,L/n^2]\) exactly the event on \([0,L]\) for \(n\) independent paths \(Y_i+w_i(s)\), where each \(w_i\) has law \(\mathsf W_L\) independently of \(Y_i\). The initial \(Y_i\) has density
\[
 g_n(y)=\frac{b_n}{n}\phi(b_n y/n),\qquad
 b_n=\sqrt{\frac{n^2(e^{2L/n^2}-1)}{2L}}\longrightarrow1,
\]
where \(\phi\) is the standard normal density. For instance the full scalar Brownian horizon in the sign representation has variance \(e^{2L/n^2}-1\), so \(Y_i=\sqrt{2L/(e^{2L/n^2}-1)}\,X_i(0)\) after putting the variance-\(2s\) paths on \([0,L]\). This uses no approximation in the time of the common intersection.

Call a coordinate feasible if \(Y+\max w\ge0\), and let \(q_n\) be this probability. Since \(\max w\ge0\), dominated convergence over \([-\max w,0]\) gives
\[
 n(q_n-\tfrac12)\longrightarrow \phi(0)\,\mathbb E\max w,\qquad
 (2q_n)^n\longrightarrow \exp(2\phi(0)\,\mathbb E\max w).
\]
Here \(\mathbb E\max w=2\sqrt{L/\pi}\) by reflection. All \(n\) coordinates have to be feasible for a common time. Conditional on this event the paths remain independent: the constraint is coordinatewise. Coordinates with \(Y+\min w\ge0\) impose no restriction, and the remaining marks have the subprobability law with density
\[
             q_n^{-1} g_n(y)\,{\bf1}_{\{-\max w\le y<-\min w\}}
\]
relative to \(dy\,\mathsf W_L(dw)\). Multiplying by \(n\) gives convergence in \(L^1\) to the stated Poisson intensity density, by domination by a constant on the straddling set and finiteness of its measure. The associated finite binomial mark process tends in total variation to \(\Pi_L\): the mark count is binomial with probability \(O(1/n)\) and mean converging to the intensity mass, and conditional mark distributions converge in total variation. The common-time test is measurable on every finite marked configuration (take the maximum over the compact interval of the minimum of its continuous paths, with the empty configuration automatic). Thus no event continuity at a grazing configuration is required. Multiplying by \(q_n^n\) proves (6).

## 4. Block-overlap bound and convergence of the long rate

Partition time into unit microscopic cells of length \(1/n^2\), and let \(I_i\) be the hit event in cell \(i\). For distinct cells at separation \(j\ge1\) there are absolute \(c,C>0\) such that
\[
                \Pr(I_i\cap I_{i+j})\le C2^{-n}e^{-c\min(\sqrt j,n)} .
\tag{7}
\]
In a single coordinate the event requires a nonnegative value somewhere in both cells. It is contained in the union of the event of nonnegative values at both left endpoints and the event that one cell starts negative and reaches zero. The probability of this last event per cell is \(O(1/n)\) by the one-coordinate Brownian representation, the bounded density of \(X(0)\), and the expectation of a Brownian maximum over time \(e^{2/n^2}-1\). The two-endpoint probability at time difference \(h\) is
\[
                    q(h)=\tfrac12-\frac1{2\pi}\arccos(e^{-h}).
\]
This is the angle of the intersection of two half-planes for a rotation-invariant two-dimensional Gaussian. Since \(\arccos(e^{-h})\ge c\min(\sqrt h,1)\), and the necessary events for the \(n\) coordinates are independent, taking \(n\)th powers gives (7). This bound covers adjacent cells and all intervening mesoscopic and macroscopic scales without independence of the original block events.

Take \(t_n=\log n\) and fix a positive integer \(L\). Group its complete microscopic cells into blocks of \(L\) consecutive cells; their number is \(m=\lfloor t_n n^2/L\rfloor\). For two distinct blocks, bound their joint hit by summing (7) over their individual cells. For lag \(j<n^2\), across each group boundary there are at most \(j\) ordered pairs of cells at that lag, so summing over all such lags costs at most \(C' m\,2^{-n}\) with \(C'\) independent of \(L\). For \(j\ge n^2\) there are at most \(O((t_n n^2)^2)\) pairs altogether, with cost \(O((t_n n^2)^22^{-n}e^{-cn})\). Bonferroni for the lower bound and the union bound for the upper, using one additional block if needed, now give
\[
 \frac{G(L)-C'}L
 \ \le\ \liminf_n \frac{p_n(t_n)}{t_n n^2 2^{-n}}
 \ \le\ \limsup_n \frac{p_n(t_n)}{t_n n^2 2^{-n}}
 \ \le\ \frac{G(L)}L .
\tag{8}
\]
Stationarity and (6) give \(G(s+t)\le G(s)+G(t)\). Also \(G\) is bounded above on each bounded positive interval by the explicit exponential bound in (3). Subadditivity therefore implies \(\lim_{L\to\infty} G(L)/L=\inf_{L>0}G(L)/L\), including along integers. Letting integers \(L\) grow in (8) gives the common limit \(H\). Separately, a union bound of \(n^2\) unit cells and (6) give \(p_n(1)=O(n^2 2^{-n})\), so (5) implies \(\alpha_n=O(n^2 2^{-n})\). For \(t_n=\log n\), (5) then gives \(p_n(t_n)=t_n\alpha_n(1+O(t_n\alpha_n+1/t_n))\). This identifies the eigenvalue rate with \(H\).

For positivity and (2), put \(Z=\int_0^{L/n^2}{\bf1}_K(X(s))\,ds\). Its mean is \(L2^{-n}/n^2\). Its second moment satisfies
\[
 n^4 2^n\,\mathbb E[Z^2]\longrightarrow 2\int_0^L (L-s)
                                      \exp(-(\sqrt2/\pi)\sqrt s)\,ds ,
\]
by the exact \(q(s/n^2)^n\) two-time formula and dominated convergence. By Cauchy–Schwarz, a hit has probability at least \(\Pr(Z>0)\ge (\mathbb EZ)^2/\mathbb E Z^2\), so this bounds \(G(L)\) below by \(L^2\) over the displayed integral with its factor 2. Dividing by \(L\) and passing to infinity yields \(H\ge(\sqrt2/\pi)^2/4=1/(2\pi^2)\). For the upper bound, use \(G(L)\le\exp((2\sqrt2/\pi)\sqrt L)\) at \(L=\pi^2/2\). This completes (1).

**Prior and scope.** Separation of the cone Laplacian is classical; compare e.g. [Ratzkin–Treibergs, *A capture problem in Brownian motion and eigenvalues of spherical domains*, §§1–2](https://www.math.utah.edu/~treiberg/drunker-submit.pdf#page=4), a different cone in a pursuit problem. Here the new step is the large-\(n\) asymptotic for the complement of one orthant, which, via §1, actually concerns the global Hölder exponent in the stated problem. The exact prior for the same eigenvalue is Humbert–Raschel’s Theorem 1, as discussed in the introduction. Their supporting numerical tables and spherical-cap lower and tubular-neighborhood upper arguments do not give the matching polynomial lower order. Further searches for first simultaneous positivity of many independent OU coordinates did not locate the equivalent (1). The proof uses no regularity of hitting-time densities, no assumed extreme-value constant or Gaussian scalar approximation of the vector event, and no restriction to observing at deterministic discrete times.
