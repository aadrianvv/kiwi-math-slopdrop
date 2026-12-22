# Exact power exponent for the minimum of Brownian-sheet line local times
Research draft for independent mathematical and priority review. This answers Khoshnevisan's Open Problem 5 as a power exponent, not as a sharp prefactor.

## 1. Statement and scope
For the ordinary scalar \((k+1)\)-parameter Brownian sheet \(W(\mathbf s,t)\), let \(\mathbf s\in[1,2]^k\) and denote by \(L_1^0(\mathbf s)\) the occupation density at zero in the \(t\) coordinate, with the continuous version in \(\mathbf s\). Thus the normalization is \(L_t^0(\mathbf s)=\lim_{\eta\downarrow0}(2\eta)^{-1}\int_0^t {\bf1}_{\{|W(\mathbf s,v)|<\eta\}}dv\) for each fixed line. For every fixed \(k\ge1\) there are \(0<c_k\le C_k<\infty\) such that, for all sufficiently small \(\epsilon>0\),
\[
 c_k\epsilon\ \le\
 \Pr\{\inf_{\mathbf s\in[1,2]^k}L_1^0(\mathbf s)<\epsilon\}
 \ \le\
 \Pr\{\inf_{\mathbf s\in[1,2]^k}L_1^0(\mathbf s)\le\epsilon\}
 \ \le C_k\epsilon\,(1+\log(1/\epsilon))^{160k+5}. \tag{1}
\]
In particular the exact logarithmic exponent is \(1\), in the original two-parameter problem and all the displayed higher-parameter cases. The power of the logarithm in the upper bound is not asserted sharp.

**Original and prior.** [Khoshnevisan's June 30, 2001 Swiss Probability Seminar slides, PDF p. 12](https://www.math.utah.edu/~davar/transparencies/SPS.pdf#page=12) label existence of the exponent Open Problem 5. The slide notes the fixed-line lower bound \(c\epsilon\); this correctly implies that any exponent \(\gamma\) satisfies \(\gamma\le1\), not the reversed comparison printed there. Khoshnevisan–Révész–Shi (*Ann. IHP Probab. Statist.* 40 (2004), 1–24, [Theorem 3.3](https://www.numdam.org/article/AIHPB_2004__40_1_1_0.pdf#page=7)) give an upper bound at scale \(\exp[-(1+o(1))\log(1/\epsilon)/(2\log\log(1/\epsilon))]\), plus logarithmic time explosion and spatial-parameter modulus estimates. Their [published §5(2), p. 23](https://www.numdam.org/article/AIHPB_2004__40_1_1_0.pdf#page=23) explicitly asks for the existence and value of this exact exponent. Local-time parameter estimates are thus established prior; the new step is to cut at logarithmic time and transfer to an OU local-time budget, allowing a polynomial parameter mesh and an asymptotically sharp killed-OU spectral bound. Targeted searches for this exact infimum power and logarithmic refinements did not locate a later proof. Other problems in those slides, including the uniform ratio ergodic theorem for unweighted \(L^1\), are not addressed.

## 2. Logarithmic-time reduction and a uniform local-time mesh
Let \(v(\mathbf s)=\prod_i s_i\) and \(U^{\mathbf s}_t=W(\mathbf s,t)/\sqrt{v(\mathbf s)}\). These are standard Brownian motions with covariance
\[
 E\,U^{\mathbf s}_tU^{\mathbf s'}_{t'}
 =c(\mathbf s,\mathbf s')\min(t,t'),\qquad
 c(\mathbf s,\mathbf s')=\prod_i\sqrt{\frac{\min(s_i,s_i')}{\max(s_i,s_i')}}.
\]
Write \(\Delta=\|\mathbf s-\mathbf s'\|_\infty\in[0,1]\); then \(0\le 1-c\le C_k\Delta\). On the interval \([-T,0]\) set \(X^{\mathbf s}_u=e^{-u/2}U^{\mathbf s}_{e^u}\). Each line is a stationary standard OU process, with driver obtained by integrating \(t^{-1/2}dU^{\mathbf s}_t\) over log-time intervals. The distinct drivers have cross quadratic variation \(c(\mathbf s,\mathbf s')\,du\). Let \(J_T(\mathbf s)\) be the semimartingale local time at zero of this OU line accumulated over \([-T,0]\).

At deterministic \(\mathbf s\), standard Brownian occupation local time scales as \(L_1^0(\mathbf s)=v(\mathbf s)^{-1/2}L_1^0(U^{\mathbf s})\). The deterministic increasing time change and the Tanaka product rule for \(U^{\mathbf s}_{e^u}=e^{u/2}X_u^{\mathbf s}\) give
\[
 L_1^0(\mathbf s)\ \ge\ v(\mathbf s)^{-1/2}
 \int_{-T}^0 e^{u/2}dL^0_u(X^{\mathbf s})
 \ \ge\ 2^{-k/2}e^{-T/2}J_T(\mathbf s). \tag{2}
\]
The rule holds on compact log-time intervals: multiply Tanaka's formula for \(|X|\) by the positive differentiable \(e^{u/2}\), and compare with Tanaka for \(|e^{u/2}X|\). Both local times in (2) admit continuous versions as functions of line parameter (for the first this is already in KRS; see also the argument following (5)), so the inequality extends from a countable dense set to all parameters. The normalization factor in (2) is important: semimartingale local time of the unnormalized sheet line would instead be \(v(\mathbf s)\) times its occupation density.

Here is a quantitative control on \(J_T\) as \(\mathbf s\) varies. With even \(p\ge2\) and \(T\ge1\),
\[
 \|J_T(\mathbf s)-J_T(\mathbf s')\|_{L^p}
 \le C_k p^2(1+T)\Delta^{1/8}. \tag{3}
\]
To see this, subtract the two Tanaka formulas with OU drift \(-X/2\). Endpoint and drift terms are bounded in \(L^p\) by \(C_k\sqrt p(1+T)\sqrt\Delta\), since \(\big||X|-|X'|\big|\le|X-X'|\). The difference of the sign stochastic integrals is a martingale whose bracket is bounded by
\[
 C_k\Delta T+C_k\int_{-T}^0{\bf1}_{\{\operatorname{sgn}X^{\mathbf s}_u\ne
                              \operatorname{sgn}X^{\mathbf s'}_u\}}\,du .
\]
This follows by the driver cross variation and \(|\operatorname{sgn}|\le1\). If signs differ then either \(|X^{\mathbf s}_u|\le a=\Delta^{1/4}\) or \(|X^{\mathbf s}_u-X^{\mathbf s'}_u|\ge a\), up to a harmless union of equality cases. The first occupation's \(n\)-th moment, for \(n=p/2\), is at most \(n![C a(1+T)]^n\): order the sampling times and use the stationary density bound and conditional OU density bounds \(C(1+\text{gap}^{-1/2})\); integrating positive gaps separately costs \(\int_0^T(1+t^{-1/2})dt\le C(1+T)\). The second occupation has \(L^n\) norm at most \(C T e^{-c_k\Delta^{-1/2}/n}\le C_k T\sqrt n\,\Delta^{1/4}\), using the pointwise Gaussian variance bound, Jensen, and \(e^{-c y}\le C_c y^{-1/2}\). Thus the bracket has \(L^{p/2}\) norm at most \(C_k p(1+T)\Delta^{1/4}\). A continuous-martingale bound \(\|M\|_{p}\le C p\|\langle M\rangle^{1/2}\|_{p}\) now yields (3). For example this bound follows by Itô's formula for \(M^p\), Hölder against \(\sup|M|^{p-2}\), and Doob's \(L^p\) inequality, with \((p/(p-1))^{p-2}\le e\).

Dyadic adjacent grid increments on the \(k\)-cube at level \(j\) number \(O_k(2^{kj})\). By (3) the \(L^p\) norm of their maximum is at most \(C_k p^2(1+T)2^{-j(1/8-k/p)}\). Compare each point with its successive dyadic approximations, and connect neighboring grid points by at most \(O_k(1)\) mesh edges. Summing over levels gives the continuous version and, for \(p\ge16k\) even and dyadic \(\ell\in(0,1]\),
\[
 \left\|\sup_{\|\mathbf s-\mathbf s'\|_\infty\le\ell}
    |J_T(\mathbf s)-J_T(\mathbf s')|\right\|_{L^p}
 \le C_k p^2(1+T)\ell^{1/16}. \tag{4}
\]
The geometric bound is uniform for those \(p\) since \(1/8-k/p\ge1/16\). The same proof for normalized Brownian lines on physical time \([0,1]\) gives continuity of their zero local times: omit the drift, replace each conditional density by \(C\,\mathrm{gap}^{-1/2}\) (including the first from time zero), and use the same pointwise difference tail. This also supplies a direct justification of the continuous occupation version used in (2), after multiplication by \(v^{-1/2}\).

## 3. The single-line soft killing bound
If \(X\) is a stationary standard OU line on a log-time interval of duration \(T\), with local time \(J_T\) at zero, then for all \(\lambda\ge1\),
\[
 E e^{-\lambda J_T}\le \exp\big[-(1/2-C\lambda^{-1/2})T\big]. \tag{5}
\]
To prove this without singular-potential regularity assumptions, use the approximating bounded potentials \(\lambda {\bf1}_{[-b,b]}/(2b)\), \(0<b<1\). The positive form on \(L^2(\gamma)\), \(\gamma\) standard one-dimensional Gaussian, is
\[
 q_{\lambda,b}(f)=\tfrac12\int |f'|^2\,d\gamma+
                    \frac{\lambda}{2b}\int_{-b}^b |f|^2\,d\gamma.
\]
For \(\|f\|_{L^2(\gamma)}=1\) and \(q_{\lambda,b}(f)\le1/2\), the second term gives some point of \([-b,b]\) where \(|f|\le C/\sqrt\lambda\). The gradient bound on this fixed compact interval then gives \(|f(0)|\le C/\sqrt\lambda+C\sqrt b\). Each half-line restriction of \(f-f(0)\) has trace zero at its endpoint. Its odd extension across zero satisfies the Gaussian Poincaré inequality (mean zero), so adding the two half-line inequalities gives
\[
 \int |f'|^2\,d\gamma\ge\|f-f(0)\|_2^2\ge(1-C/\sqrt\lambda-C\sqrt b)_+^2.
\]
Functions with \(q_{\lambda,b}(f)>1/2\) already obey the resulting lower form bound. Thus the semigroup norm with this bounded potential, by the spectral theorem and Feynman–Kac, is at most \(\exp[-(1/2-C/\sqrt\lambda-C\sqrt b)T]\). Test against \(1\), and let \(b\downarrow0\) using the continuous spatial local time of one OU line and dominated convergence of the exponentials. Its diffusion coefficient is one, so the potential normalizes to semimartingale local time. This proves (5). In particular \(\Pr(J_T\le j)\le e^{\lambda j}e^{-(1/2-C/\sqrt\lambda)T}\).

## 4. Threshold and union estimate
Write \(r=\log(1/\epsilon)\), \(T=2r-10\log r\ge1\) for large \(r\), and \(a=2^{k/2}r^{-5}\). From (2), \(\inf L_1^0\le\epsilon\) implies \(\inf J_T\le a\). Choose a dyadic mesh \(\ell\asymp r^{-160}\) (no larger than this value), and even \(p=2\lceil r\rceil\ge16k\) eventually. By (4), the modulus at that mesh has \(L^p\) norm at most \(C_k r^{-7}\), so exceeding \(a\) has probability at most \((C_k r^{-2})^{2\lceil r\rceil}=o(\epsilon)\). Otherwise one mesh point has \(J_T\le2a\). Apply (5) with \(\lambda=r^4\): the single-line probability is at most \(C_k e^{-r}r^5\), since \(2\lambda a=O_k(1/r)\) and \(C \lambda^{-1/2}T=O(1/r)\). The grid has at most \(C_k r^{160k}\) points, so a plain union bound, with no spatial independence assumed, gives the last bound of (1). For the first bound of (1), choose the one line \(\mathbf s=\mathbf1\): its zero local time at time 1 has the law of \(|N(0,1)|\) by Lévy's identity. This also proves the exact exponent for either strict or weak threshold.