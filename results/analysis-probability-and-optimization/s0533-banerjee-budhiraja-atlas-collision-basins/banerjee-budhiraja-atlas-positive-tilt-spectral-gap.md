# Spectral-gap transition for the product equilibria of the infinite Atlas model

Proposed proof, 19 December 2026. Target: the positive-tilt attraction problem discussed in Banerjee–Budhiraja, [Domains of attraction of invariant distributions of the infinite Atlas model](https://arxiv.org/pdf/2103.10508#page=9), §2, and the absolutely continuous weak-attraction conclusion of [Extremal invariant distributions of infinite Brownian particle systems with rank dependent drifts](https://arxiv.org/pdf/2207.08331#page=9), Theorem 3.3 and Corollary 3.4 (PTRF 190, 2024). We prove a uniform-in-time spectral estimate for the actual infinite stationary dynamics. This is not a solution to their full non-absolutely-continuous basin problem or the deterministic-local-time criterion in Remark 3.9.

Let \(g=(g_0,g_1,\ldots)\in\ell^2\), and consider their unit-variance rank-based system: independently driven named Brownian particles in increasing rank \(j\) have instantaneous drift \(g_j\), ranks numbered from zero. Let \(P_t\) be the Markov semigroup of successive gaps \(Z_i=X_{(i)}-X_{(i-1)}\), \(i\ge1\). Put
\[
  \bar g_i=i^{-1}\sum_{j=0}^{i-1}g_j,\qquad
  r_i=i(a+2\bar g_i),\qquad \pi_a^g=\bigotimes_{i\ge1}{\rm Exp}(r_i).
\]
Use any of the parameters in Banerjee–Budhiraja Theorem 3.3: \(a>-2\inf_i\bar g_i\), and the admitted endpoint if \(g\in D_1\) there. In the latter case \(a=0\) and \(r_i>0\). As usual \({\rm Exp}(r)\) means rate \(r\). Write \(\lambda_{a,g}\) for the best constant for which
\[
 \|P_t f-\pi_a^g f\|_{L^2(\pi_a^g)}
 \ \le e^{-\lambda_{a,g}t}\|f-\pi_a^g f\|_{L^2(\pi_a^g)}
 \quad(t\ge0).
\]
Then, with \(c=\inf_{i\ge1}r_i/i\),
\[
 \boxed{\quad c^2/32\ \le\lambda_{a,g}\ \le a^2/8
 \quad(a>-2\inf_i\bar g_i),\qquad
 \lambda_{0,g}=0\quad\text{at the admitted endpoint}.\quad}                 \tag{1}
\]
In particular at strict parameters \(c>0\): if \(\gamma=f\pi_a^g\) and \(f\in L^2\), then
\[
 \|\gamma P_t-\pi_a^g\|_{\rm TV}
 \le \frac12 e^{-c^2t/32}\|f-1\|_2.
\]
We use the usual probability total variation, half the \(L^1\) distance for densities. At any admitted parameter, \(\gamma P_t\to\pi_a^g\) in total variation for all \(\gamma\ll\pi_a^g\), with no rate asserted for arbitrary \(L^1\) densities.

**Prior and scope.** Finite reversibility and the product law are [Pal–Pitman 2008](https://arxiv.org/pdf/0704.0957#page=8), Theorem 8(i). [Sarantsev–Tsai 2017](https://arxiv.org/pdf/1608.00628#page=9), Theorem 1.2 and §3.1, already prove stationary finite-horizon path approximation by such reversible systems at the strict parameters. Thus infinite gap reversibility there is a direct consequence of prior work. Combining it with Banerjee–Budhiraja's ergodicity also gives qualitative TV by the standard selfadjoint semigroup argument. We do not present either observation by itself as a new theorem. The new estimate uses stationary approximants with uniformly good **both-end** rate profiles; Sarantsev–Tsai (2.11) instead has upper-end slope of order \(1/m\). The closer Banerjee–Budhiraja [discussion after (2.9)](https://arxiv.org/pdf/2103.10508#page=10) already suggests a different reversible finite taper with comparable both-end rates in the ordinary Atlas case. Their indicated analogy is with the entropy-distance estimate of [Dembo–Jara–Olla 2019](https://arxiv.org/pdf/1709.04085#page=4), Proposition 1.3, and they note the missing link to the infinite model; these passages do not give (1).

## 1. Finite stationary comparisons and their form

Use \(N=2m\) named particles and drifts \(g_0,\ldots,g_{m-1}\) followed by \(m\) copies of \(-a-\bar g_m\). Their arithmetic mean is exactly \(-a/2\). Thus the equilibrium gap rates from Pal–Pitman are
\[
 r_i^{(m)}=
 \begin{cases}
 r_i,&1\le i\le m,\\
 (a+2\bar g_m)(2m-i),&m<i<2m .
 \end{cases}                                                            \tag{2}
\]
All are positive, including at the admitted zero endpoint. For the strict branch,
\(r_i^{(m)}\ge c\min(i,2m-i)\). In both branches the drifts are bounded uniformly in \(m\), and \(r_i^{(m)}\le C i\) for a finite constant independent of \(m,i\). Initialize the gap process at its product law \(\pi^{(m)}\), with named particles in increasing order and the bottom at zero.

For these finite gaps, \(A=2I-S-S^\top\) is the Brownian covariance matrix (\(S\) here is the one-step shift in dimension \(N-1\)). The gap drift is \(-Ar^{(m)}/2\), and at the \(i\)-th face reflection is along \(Ae_i\). Hence the stationary generator is the Neumann realization of \((2p)^{-1}\nabla\cdot(pA\nabla)\), where \(p\) is the product density of \(\pi^{(m)}\). Its closed form is
\[
 {\cal E}_m(F,F)=\frac12\int \sum_{i=1}^{N}|\partial_iF-\partial_{i-1}F|^2
             \,d\pi^{(m)},\qquad \partial_0F=\partial_NF=0.                \tag{3}
\]
For clarity, the form domain is the whole weighted Sobolev \(W^{1,2}(\pi^{(m)})\), not the space of functions satisfying the generator boundary condition. This is the standard finite conormal Neumann form: after \(z=A^{1/2}x\) it is the normal-reflecting Brownian form with constant drift \(-A^{1/2}r^{(m)}/2\) on the polyhedral cone \(A^{-1/2}\mathbb R^{N-1}_+\). Integration by parts gives the conormal generator and vanishing boundary flux condition \((A\nabla F)_i=0\) at face \(i\); normal reflected diffusion on that convex cone is unique. Equivalently, this is the finite derivation in Dembo–Jara–Olla §2, (2.9)–(2.11), with the product density in (2) substituted. The weighted form closure is the stated Sobolev space: cut off at large radius, extend across the flat faces in the gap coordinates by coordinate reflection on compact sets, and approximate by convolution, using local upper and lower bounds on \(p\).

For smooth \(F\), independence and the one-dimensional exponential Poincaré inequality give
\[
 \operatorname{Var}_{\pi^{(m)}}F
 \le 4 \int \sum_{i=1}^{N-1}\frac{|\partial_i F|^2}{(r_i^{(m)})^2}\,d\pi^{(m)}
 \le \frac{32}{c^2}{\cal E}_m(F,F)                                       \tag{4}
\]
on the strict branch. For the first inequality, the rate-\(r\) one-dimensional bound is \(4/r^2\), by bounding variance by \(\int |F-F(0)|^2\,d{\rm Exp}(r)\), integrating by parts, and applying Cauchy–Schwarz; tensorization is the variance decomposition for independent variables. For the second, any \(u_0=u_N=0\) satisfies \(\sum_{i=1}^{N-1}|u_i|^2/\min(i,N-i)^2\le4\sum_{i=1}^N|u_i-u_{i-1}|^2\): apply the ordinary discrete Hardy inequality to the prefix sums of differences up to the midpoint and then in reverse from the other endpoint. Density gives (4) throughout the form domain. By the finite semigroup spectral theorem, every mean-zero \(F\) therefore satisfies \(\|P_t^{(m)}F\|_2\le e^{-c^2t/32}\|F\|_2\).

## 2. Finite-time convergence with the new top drifts

Here are the weak-limit details so that no exchange of large-system and large-time limits is required. Write initial gaps as independent unit exponentials \(E_i/r_i^{(m)}\). For all allowed \(j\), the \(j\)-th named starting position is at least \(\underline x_j=\sum_{i=1}^j E_i/(Ci)\). This grows like \(C^{-1}\log j\) almost surely; the centered terms form a convergent square-summable independent series. If \(W_j\) is the named Brownian driver and \(H\) bounds all absolute drifts, then
\[
 \inf_{s\le T}X_j^{(m)}(s)\ \ge\ \underline x_j+\inf_{s\le T}W_j(s)-HT.
\]
For any fixed \(T\) the right-hand side goes to \(+\infty\) a.s. as \(j\to\infty\), by the Gaussian reflection bound conditional on the independent \(E_i\). Its joint field law is independent of \(m\). Thus the probability that any label \(j\ge J\) enters any fixed bounded-below observation region \((-\infty,M]\) on \([0,T]\) tends to zero as \(J\to\infty\), uniformly in \(m\).

The initial positions of every fixed finite list have exactly the desired prefix law for all sufficiently large \(m\). The Brownian modulus of continuity plus \(H|t-s|\) gives joint tightness of finite named path lists and their drivers. Extend the finite arrays with unused Brownian drivers and arbitrary dummy coordinates, and take a subsequential joint Skorokhod limit on the countable product, including all \(E_i\). The drivers in the limit are Brownian relative to the joint past of the limiting arrays: their finite-vector increment characteristic functions factor from every bounded continuous test of finitely many initial variables and past positions or drivers in the approximants, and hence in the limit; then use a monotone class. Each limiting \(X_j-X_j(0)-W_j\) is \(H\)-Lipschitz. In particular every named difference has bracket \(2t\), and ties occupy zero Lebesgue time by occupation density.

The limiting paths satisfy the same coordinatewise lower bound. To pass to the drift integral of a fixed name \(j\), first restrict its whole trajectory to a finite upper level \(M\), with error probability arbitrarily small uniformly in the approximants and the limit. The preceding lower bound then lets one compute its rank using only finitely many names, with another arbitrarily small error probability uniform in the arrays. Among those finitely many coordinates, uniform path convergence and the zero tie-time property give rank convergence for almost every time. For large \(m\) all these ranks see the original \(g\); bounded convergence now identifies the original drift integral. This verifies the infinite named SDE. The initial data belong to the admissible space by their logarithmic lower bound, and weak uniqueness is Banerjee–Budhiraja Theorem 2.1 (citing Sarantsev). The same localization proves finite-coordinate ranked gap path convergence on \([0,T]\): use high \(M\) containing the first few named paths, remove late names, and use uniform continuity of finite sorting. Every subsequential limit being unique, the convergence holds along the sequence.

## 3. Infinite semigroup and the upper bounds

The weak stationary path limit is reversible on every finite horizon. For centered bounded continuous cylinders \(F,G\) their stationary pair expectations at times \(0,t\) converge, and their variances converge (indeed the initial finite marginals eventually agree exactly). The finite bound from (4) therefore gives
\[
 |\langle F,P_tG\rangle_{\pi_a^g}|\le e^{-c^2t/32}\|F\|_2\|G\|_2 .
\]
Bounded continuous cylinder functions are dense in \(L^2(\pi_a^g)\). Thus we have the infinite contraction without needing to identify a core for the infinite generator.

For the converse bound take any finitely supported real sequence \(u_i\), \(u_0=0\), and \(F=\sum_{i\ge1}u_i(Z_i-1/r_i)\). In the finite system, for \(m\) larger than the support, the form (3) and \(1-e^{-tx}\le tx\) give
\[
 \tfrac12\mathbb E[(F(Z^{(m)}(t))-F(Z^{(m)}(0)))^2]
 \le \frac t2\sum_{i\ge1}(u_i-u_{i-1})^2 .
\]
The weak limit and nonnegativity give the same upper bound for the infinite process, with no moment convergence needed. A putative infinite spectral rate \(\lambda\) forces the left side to be at least \((1-e^{-\lambda t})\operatorname{Var}_{\pi_a^g}F\), by stationarity and Cauchy–Schwarz. Dividing by \(t\) and letting \(t\downarrow0\) shows
\[
 \lambda\le
 \frac{\tfrac12\sum_{i\ge1}(u_i-u_{i-1})^2}{\sum_{i\ge1}u_i^2/r_i^2}.       \tag{5}
\]
For \(a>0\), \(r_i/i\to a\). Choose \(u_i=\sqrt i\) for \(L\le i\le L^2\), linearly ramp from zero at \(\lfloor L/2\rfloor\) to \(\sqrt L\) and from \(L\) at \(L^2\) back to zero at \(2L^2\). The two ramps cost \(O(1)\) in the numerator, the middle contributes \((1/8+o(1))\log L\), and its contribution to the denominator is \((a^{-2}+o(1))\log L\). This gives \(a^2/8\). For \(a=0\), take a unit-height triangular tent supported on \([L,2L]\). The numerator is \(O(1/L)\), whereas the denominator is at least \(c_0L/(\max_{L\le i\le2L}r_i)^2\). Since \(r_i/i\to0\), (5) gives zero.

Finally (reversible) densities evolve by \(P_t\). The positive-rate TV bound follows from \(L^1\le L^2\). At the admitted endpoint, each selfadjoint \(P_t=P_{t/2}^2\) is a positive contraction. If \(P_1f=f\), then \(\|P_sf\|=\|f\|\) for \(0<s<1\) by contractions and the semigroup law, so positivity forces \(P_sf=f\). Ergodicity from Banerjee–Budhiraja Theorem 3.3 makes such functions constant. Thus \(P_1^n f\to\pi_a^g f\) in \(L^2\), and the contraction extends convergence to arbitrary real times. At all admitted parameters, truncating \(L^1\) densities and using \(L^1\) contraction gives the unaveraged total-variation statement. None of these arguments makes convergence of expectations of unbounded additive local times automatic.
