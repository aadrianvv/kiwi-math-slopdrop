# Càdlàg and quasi-left-continuous realization in the heat-kernel row topology

Research companion, December 2026. Use the canonical Polish realization and Banach-space notation of the [main theorem](GENERAL-MEASURES.md). This note strengthens its semigroup result, not the definition of the topological state space.

**Theorem.** Under the hypotheses of [the heat-row construction](GENERAL-MEASURES.md), the constructed symmetric Markov semigroup on the canonical Polish space \(X\) admits, for **every** regular initial state \(x\in X\), a conservative càdlàg strong Markov process in that very topology. It is quasi-left-continuous. In the \(L^2\) Towsner case, its transition densities remain the finite jointly continuous pointwise kernels of that construction, with the original density arrays. This does not assert that the raw unpruned row closure is a possible Feller state space at all starting points, or that the original redundant labels must be kept.

Earlier right-process realization of abstract \(L^p\)-resolvents goes back to [Beznea–Boboc–Röckner, Theorem 2.2 and Corollary 3.4](https://arxiv.org/pdf/math/0512524#page=8), with Lusin enlargements and quasi-regularity. [Beznea–Cîmpean–Röckner](https://arxiv.org/abs/2410.04861) construct càdlàg/Hunt processes via Lyapunov conditions and resolvent-generated topologies; [their counterexample to general strong-Feller path realization](https://arxiv.org/abs/2211.14789) makes clear that strong Feller alone does not justify a path claim. Here the special feature is compatibility with the **same** canonical \(L^p\)-heat-row topology and its diagonally consistent continuous densities in the Hilbert case; the direct proof uses a time-shifted Bochner row martingale and prunes precisely the irregular entrance points. We do not claim priority for existence of right processes in the abstract resolvent setting.

## 1. Recap and rational skeleton

Write \(Z\) for the closed support of the countable product embedding of the rational heat-kernel rows into \(\mathcal Z=\prod_{h\in\mathbb Q_+}L^p(\pi)\), with \(p=2\) in the Hilbert heat-kernel case and \(p=1\) otherwise. For \(z\in Z\) and \(t>0\) there is a row \(g_t(z)\), a probability density on the original reference space. It satisfies
\[
g_{s+t}(z)=P_t g_s(z), \qquad
T_s(z,\cdot)=\Phi_* (g_s(z)\pi).
\tag{1}
\]
Here \(P_t\) acts on densities by symmetry. The row \(g_t(z)\) is jointly continuous in \((t,z)\) at positive times in \(L^p\), so \(T_t(z,\cdot)\) is jointly continuous in total variation there, on the *whole* \(Z\). The closed-support measure \(\mu\) on \(Z\) is reversible and invariant. The regular set \(X\subset Z\) is \(G_\delta\) and has full \(\mu\)-measure. It is specified by countably many variance limits (5) of [the heat-row construction](GENERAL-MEASURES.md). Every positive-time transition from anywhere in \(Z\) is absolutely continuous with respect to \(\mu\), hence charges \(X\) fully. The established pinning is \(T_t(x,\cdot)\Rightarrow\delta_x\) on \(X\) as \(t\downarrow0\), jointly as the starting point varies in \(X\).

Given \(x\in X\), use the chain with these kernels at nonnegative rational times, starting at \(x\), obtained from the consistent finite-dimensional laws. Denote it \(Y_q\) and use its rational natural filtration \(\mathcal F_q^{\rm rat}\) (completion makes no difference here). For each \(h\in\mathbb Q_+\), fix \(c=h/2\). Subdivide rational time into blocks with rational endpoints of length \(h/4\). On a block \([a,b]\) ending at rational time \(b>0\), use the \(L^p(\pi)\)-valued conditional martingale
\[
M_q=\mathbb E_x[g_c(Y_b)\mid\mathcal F_q^{\rm rat}]
    =g_{c+b-q}(Y_q),\qquad q\in[a,b]\cap\mathbb Q .
\tag{2}
\]
The right equality includes \(q=b\) and follows from the Markov property on the skeleton and the original-row identity: for \(s>0\),
\[
\int g_c(y)\,T_s(z,dy)
     =\int p_c(w,\cdot)\,g_s(z)(w)\,\pi(dw)
     =g_{s+c}(z).
\]
These are Bochner integrals. In \(p=1\) the integrand vector has norm one. In \(p=2\), for any positive time \(s\) and any row \(g_s(z)\) the expected vector norm is at most
\(\|g_s(z)\|_2\left(\int\|p_c(w,\cdot)\|_2^2\,d\pi(w)\right)^{1/2}\), finite by the Hilbert–Schmidt kernel assumption. In particular the terminal vector of (2) is integrable for every actual starting point \(x\).

## 2. Càdlàg paths on the raw closure

Here is an explicit regularization of (2) that needs no Radon–Nikodym property of the Banach space. Select finite-valued simple approximations \(U_j\) to \(g_c(Y_b)\) in mean Banach norm so fast that the expected norm errors are at most \(2^{-3j}\). Their conditional martingales \(M_q^j\) take values in finite-dimensional spans of the simple values. Each coordinate has one-sided limits at all times along the rational skeleton, almost surely by the upcrossing inequality for bounded scalar martingales. More precisely, an upcrossing bound on every finite ordered rational set, exhausted by finite sets, yields finite crossing counts for every rational level interval. The resulting one-sided limits give a càdlàg right-limit extension on \([a,b)\) with the specified terminal value at \(b\). Conditional Jensen and Doob's weak \(L^1\) maximal inequality (first on finite rational subsets, then their increasing union) give
\[
\mathbb P_x\left(\sup_{q\in[a,b]\cap\mathbb Q}\|M_q-M_q^j\|_p>2^{-j}\right)
  \le 2^j\,\mathbb E_x\|g_c(Y_b)-U_j\|_p
  \le 2^{-2j}.
\tag{3}
\]
Thus almost surely \(M_q\) is uniformly approximated on the rational block by such vectors. It has one-sided limits in the Banach norm and its right-limit extension (with terminal value retained) is càdlàg, by taking the uniform limit of the càdlàg extensions of the approximants. We have not assumed that the rational filtration has a right-continuous augmentation or that each approximating conditional martingale is initially right-continuous.

On the rational block, (1) and (2) give
\[
g_h(Y_q)=P_{h-c-b+q}M_q .
\tag{4}
\]
The operator time in (4) lies in \([h/4,h/2]\). The map \((v,f)\mapsto P_vf\) on that interval times \(L^p\) is jointly norm continuous by contraction and positive-time strong continuity. Thus this row has one-sided limits and a càdlàg extension along the block. At every rational time \(q\), the rational \(Y_{q+s}\) tends to \(Y_q\) in probability as positive rational \(s\downarrow0\): condition on \(Y_q\in X\) and use the known stochastic continuity of \(T_s\), then bounded convergence for the conditional probabilities of leaving any ball about that random starting point. Therefore each row's right limit at a rational time is its given value, almost surely. Countability of rows, of blocks, and of rational times makes all these facts hold simultaneously; in particular adjacent blocks paste using the given rational endpoint and the next block's right continuity. With a bounded summably weighted product metric, coordinatewise one-sided limits give the same limits in the product. The row vector limits belong to \(Z\), which is closed. This gives a \(Z\)-valued càdlàg path at all times, obtained as the right extension of the rational skeleton, starting at \(x\).

For measurability one can use the Polish Skorokhod space \(D([0,\infty),Z)\). Evaluation at the countable rational times is Borel and distinguishes all càdlàg paths; its image is Borel, with Borel inverse onto it, by Lusin–Souslin. Thus the extension is a measurable operation on a conull set of rational skeletons, separately for each start, and may be set to a fixed constant path on the complement. Since the skeleton laws depend measurably on the initial state (first on cylinder sets, then by a monotone-class argument), the resulting path laws do as well. Write the extended path \(Z_u\) for \(u\ge0\), using the subscript to distinguish it from the space \(Z\).

## 3. The full-time Markov and stopping-time laws on \(Z\)

The finite-dimensional distributions of \(Z_u\) at real times are the transition laws specified by \(T_t\). Approximate each distinct positive time from above by rationals, preserving order; the random coordinates converge by right continuity. The iterated kernel integrals converge to the prescribed integrals by positive-time joint total-variation continuity. One elementary verification for bounded continuous cylinder tests works backwards: if \(f_n(y)\to f(y)\) pointwise with uniformly bounded norm, and the transition measures \(T_{s_n}(x_n,\cdot)\) converge in total variation to \(T_s(x,\cdot)\), then \(\int f_n\,d T_{s_n}(x_n,\cdot)\to\int f\,dT_s(x,\cdot)\), by bounded convergence for the fixed limit measure. Induction on the cylinder length gives the assertion. It follows that the usual natural completed filtration \(\mathcal F_u^0\) has the deterministic-time Markov property. This uses a standard monotone class over finite-coordinate past tests.

Let \(\mathcal F_u=\bigcap_{v>u}\mathcal F_v^0\) be its completed right-continuous augmentation. For \(s>0,\ u_j\downarrow u\) with \(u_j<u+s\), the backwards martingale theorem and the deterministic-time Markov property give, for bounded continuous \(f\),
\[
\mathbb E_x[f(Z_{u+s})\mid\mathcal F_u]
 =\lim_j T_{u+s-u_j}f(Z_{u_j})=T_s f(Z_u).
\]
The last equality uses path right continuity and positive-time joint total-variation continuity on all of \(Z\). Extend to bounded Borel \(f\) by the monotone class theorem. If \(S\) is a bounded stopping time, its dyadic ceiling \(S_j=2^{-j}\lceil2^j S\rceil\) is a discrete stopping time, with \(\mathcal F_S\subseteq \mathcal F_{S_j}\) and \(S_j\downarrow S\). For \(A\in\mathcal F_S\), the deterministic-time identity applied to \(S_j\) gives
\[
\mathbb E_x[\mathbf1_A f(Z_{S_j+s})]
  =\mathbb E_x[\mathbf1_A T_s f(Z_{S_j})].
\]
Take \(j\to\infty\) using path right continuity and continuity of \(f,T_sf\); again the monotone class theorem gives all bounded Borel \(f\). Localizing at bounded stopping times gives the strong Markov transition identity on \(\{S<\infty\}\). Iterating the deterministic positive-delay kernels yields the conditional laws of all future finite-dimensional observations. Nothing here used pinning at time zero for \(Z_S\), or assumed that \(Z_S\in X\). It used the continuity of \(T_s\) only for *positive* \(s\).

## 4. All right values are regular; all left limits are regular too

Since \(X\) is \(G_\delta\) in \(Z\), its complement is the countable union of closed sets. Fix one closed set \(D\subseteq Z\setminus X\), and let \(S=\inf\{u\ge0: Z_u\in D\}\). The càdlàg adapted path is progressively measurable; the [début theorem](https://arxiv.org/abs/1001.3619) makes \(S\) a stopping time in the complete right-continuous filtration. On \(S<\infty\), choose hit times approaching \(S\) from above and use right continuity and closedness to get \(Z_S\in D\). The dyadic ceilings used above need not themselves be hit times and are not asserted to lie in \(D\); their states converge from the right to this attained hit and suffice in the positive-delay strong Markov proof.

For each bounded resolvent test \(g=R_m\mathbf1_A\) and rational \(h>0\) from the definition of \(X\), let \(H_{h,g}(z)=\langle g_h(z),g\rangle\), a bounded continuous function on \(Z\). For \(0<s<h\),
\[
\sup_{z\in Z}|H_{h,g}(z)-H_{h-s,g}(z)|
   \le \|P_sg-g\|_\infty\le2s
\tag{5}
\]
by (1) and the resolvent modulus. The variance \(V_{h,g}(s,Z_S)\) defining regularity is the conditional mean of
\((H_{h-s,g}(Z_{S+s})-H_{h,g}(Z_S))^2\), by the strong Markov identity (at a bounded truncation of \(S\), restricted to \(S\le M\)). The assertion about the mean follows from (1); thus the second moment here is exactly the variance. By (5) and path right continuity, the random square tends to zero on \(S\le M\) and is uniformly bounded. Hence the expectation of \(\mathbf1_{\{S\le M\}}V_{h,g}(s,Z_S)\) tends to zero. Its monotone nonnegative limit as \(s\downarrow0\) is zero almost surely on that event. Countably many tests prove \(Z_S\in X\) almost surely on \(S\le M\), a contradiction. Take the union over integers \(M\) and closed pieces \(D\). Consequently for every initial \(x\in X\), almost surely the path lies in \(X\) at **all** times, not merely each deterministic time.

For a stationary start under \(\mu\), there are no jumps at fixed deterministic \(t>0\). In fact stochastic continuity and stationarity imply \(Z_{t-s}\to Z_t\) in probability as \(s\downarrow0\); because the left limit exists, it equals \(Z_t\) almost surely. On an interval \([0,L]\) with integer \(L\ge1\), define the time-reversed càdlàg path by \(R_s=Z_{(L-s)-}\) for \(0\le s<L\), and \(R_L=Z_0\). It is right-continuous at \(0\) because the original left limit at \(L\) exists; the terminal convention is compatible with the original right continuity at \(0\). Reversibility and no fixed-time jumps give equality of its finite-dimensional laws with those of the original path. Countable rational evaluations determine the law on \(D([0,L],Z)\), so the reversed path lies in \(X\) at all times almost surely. This transfer can be understood in the completed path laws: the event of hitting one of the closed bad sets is analytic, a projection of the Borel relation between càdlàg paths and time, and hence universally measurable. Therefore all original left limits at times in \((0,L]\) are in \(X\) almost surely. Integer \(L\) give all positive times.

For an arbitrary start \(x\in X\), the law at each \(\varepsilon>0\) is absolutely continuous with respect to \(\mu\). By the Markov property the entire future path law after \(\varepsilon\) is the mixture from that state distribution, hence absolutely continuous relative to the stationary future path law. Thus its left limits at times \(>\varepsilon\) are in \(X\). Let \(\varepsilon\downarrow0\) through a countable sequence. We have established càdlàg paths with values and left limits in the Polish **subspace** \(X\), whose topology is unchanged by choosing a complete compatible metric. In particular no removal of positive-probability starting states or artificial instantaneous splitting is needed. The inclusion \(D([0,\infty),X)\to D([0,\infty),Z)\) is an injective Borel map (coordinate evaluations verify measurability), so Lusin–Souslin also gives the path laws measurably on the claimed \(X\)-valued càdlàg space. The finite-dimensional positive-delay strong Markov identities of §3 now also determine the conditional law of future càdlàg path events.

## 5. Quasi-left continuity

Here one may now work on \(X\) itself. Choose a countable point-separating collection of bounded continuous functions \(a_j\) on the Polish space \(X\), for example bounded distances to a countable dense sequence. For every positive integer \(\lambda\) form the bounded continuous test \(f=R_\lambda^T a_j=\int_0^\infty e^{-\lambda t} T_t a_j\,dt\). It is continuous by dominated convergence and positive-time Feller. These tests, over \(j,\lambda\), separate points, because \(\lambda R_\lambda^T a_j(x)\to a_j(x)\) by stochastic continuity and Abel averaging. The resolvent identity yields
\[
T_t f-f=\int_0^t T_s b\,ds,\qquad b=\lambda f-a_j.
\]
This follows by differentiating the shifted exponential integral, or integrating its difference quotient; all functions are bounded. The deterministic Markov property proves that
\[
N_t=f(Z_t)-f(Z_0)-\int_0^t b(Z_u)\,du
\]
is a square-integrable martingale on bounded horizons, for every initial state.

For each compact \(K\subset X\), the joint weak continuity at time zero applied to \(f,f^2\) implies
\(\sup_{x\in K}\mathbb E_x|f(Z_\delta)-f(x)|^2\to0\). Indeed otherwise take a convergent subsequence of the offending initial points in \(K\). Since the drift integral is at most \(\delta\|b\|_\infty\), Doob's \(L^2\) inequality on \(N\) implies, for each \(\eta>0\),
\[
\lim_{\delta\downarrow0}\sup_{x\in K}
\mathbb P_x\!\left(\sup_{u\le\delta}|f(Z_u)-f(x)|>\eta\right)=0.
\tag{6}
\]
Let \(S_j\uparrow S\) be stopping times with \(S_j<S\) on \(\{S<\infty\}\). On \(\{S\le M\}\) the random states \(Z_{S_j}\) form a tight sequence, since their paths converge to \(Z_{S-}\in X\). Formally one may set a default fixed value off that event; the resulting variables converge almost surely and their laws are uniformly tight. On \(S\le M\), with \(Z_{S_j}\) in a chosen compact set and \(S-S_j\le\delta\), the difference \(|f(Z_S)-f(Z_{S_j})|\) is bounded by the short-future maximum of that test after \(S_j\). By strong Markov and (6), for any \(\eta>0\) its probability of exceeding \(\eta\) can be made arbitrarily small: first select a compact set by tightness; then take \(\delta\) small; then take \(j\) large. On bounded-event truncations use \(S_j\wedge(M+1)\), which does not change the estimate there. Thus \(f(Z_S)=f(Z_{S-})\) almost surely on \(S\le M\). The countable separating tests and \(M\uparrow\infty\) imply \(Z_S=Z_{S-}\) on \(S<\infty\), which is quasi-left continuity.
