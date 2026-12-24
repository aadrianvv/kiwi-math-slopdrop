# The slow-refresh total-variation plateau

Use the supercritical dynamical-percolation torus model of [the sharp mixing theorem](peres-stauffer-steif-supercritical-optimal-annealed-mixing.md), with fixed \(d\ge2,\ p_c<p<1\), and start \(X_0=0,\eta_0\sim\pi_p\) independently. Write \(D_n(t)=\|\mathcal L(X_t)-u\|_{\mathrm{TV}}\). If \(t_n/n^2\to\infty\) and \(\mu_n t_n\to0\), then
\[
 \boxed{D_n(t_n)\longrightarrow 1-\theta(p).}                            \tag{1}
\]
Moreover, if \(\mu_n n^2\to0\), the \(\varepsilon\)-mixing time is \(\asymp n^2\) for every fixed \(1-\theta(p)<\varepsilon<1\), whereas it is \(\asymp \mu_n^{-1}\) for every fixed \(0<\varepsilon<1-\theta(p)\). No claim is made at equality. These are annealed walker estimates, not quenched or full-state ones.

This sharpens [Peres–Stauffer–Steif Remark 1.8](https://arxiv.org/pdf/1308.6193#page=3), which illustrates the different accuracy regimes when essentially no edge in the entire torus refreshes before the diffusive clock, for very high \(p\). Their Theorem 1.7 provides both lower time bounds and the companion proves the sharp low-accuracy upper bound. The new feature here is the exact intermediate TV plateau even when the number of refreshes in the torus diverges. We use only the static torus giant inputs and the size-biased-set growth method justified in the companion.

## 1. Put the entire motion between two static graphs

Fix \(p_c<q<p<Q<1\). On a time horizon \([0,t]\), the edges that are open throughout have product density \(p e^{-\mu(1-p)t}\), and those that are ever open have product density \(1-(1-p)e^{-\mu p t}\). For every sequence with \(\mu t=o(1)\), thin the former to obtain a static Bernoulli-\(q\) graph, and enlarge the latter by independent edge coins to a static Bernoulli-\(Q\) graph, for \(n\) large. Write \(G_-,G_+\) for their giants. The underlying joint pair of graph fields is independent across edges (though the two values on a given edge are dependent). All actual edges in the interval contain the lower graph and are contained in the upper graph, so \(G_-\) is present at all times. Hereafter \(H\) is the high-probability translation-invariant event on which the corresponding static giant size, uniqueness and connected-isoperimetric properties of the companion hold. More precisely use \(|G_\pm|/N\to\theta(q),\theta(Q)\) in probability, the absence with high probability of any second component of a fixed positive volume fraction, and for \(G_-\) the connected-set property (1) of the companion. One may require two-sided size errors \(o(1)\) by a deterministic diagonal choice. On \(H\), \(G_-\subset G_+\). In what follows define giants arbitrarily on \(H^c\) (ties can instead be assigned the empty set to preserve translation equivariance). Put \(D=\theta(Q)-\theta(q)\). Thus
\[
 E[1_H|G_+\setminus G_-|/N]=D+o(1).
 \tag{2}
\]
All \(o(1)\) statements in this manuscript with \(q,Q\) fixed are as \(n\to\infty\).

## 2. Mixing on the union giant after a macroscopic-set entrance

For each deterministic realization of the environmental path and the auxiliary coins on \(H\), from any vertex in \(G_-\) the walk remains in \(G_+\) throughout the horizon. Every quenched propagator restricted to \(G_+\) is doubly stochastic (the instantaneous generators are symmetric and have no boundary edges out of \(G_+\)). In particular, if its initial law is uniform on \(G_-\), the density relative to counting measure in \(G_+\) at every time is at most \(1/|G_-|\). By translation invariance of the external random environment and the two static graphs, this gives the following averaged bound for the actual fixed-origin start, at every \(s\le t\):
\[
 E\!\left[1_H1_{\{0\in G_-\}}\,
          P^\eta_0(X_s\notin G_-)\right]
  = E\!\left[\frac{1_H}{N}\sum_{x\in G_-}P^\eta_x(X_s\notin G_-)\right]
  \le D+o(1).                                                            \tag{3}
\]
The right error is independent of \(s\).

Sample at integer times up to \(k=\lfloor t/2\rfloor\), and use the exact size-biased evolving-set coupling on the full torus from the companion. Fix a positive constant \(\beta<\theta(q_0)/4\) for some \(q_0\in(p_c,p)\) and restrict below to \(q\ge q_0\); thus \(\beta\) is independent of how closely \(q,Q\) approach \(p\). Let \(T\) be the first set of size \(\ge\beta N\). On \(H\) call an index useful if \(|S_i\cap G_-|\ge |S_i|/2\). Conditional on the fixed quenched data and the set history, if an index is not useful then \(X_i\notin G_-\) with conditional probability at least \(1/2\). Consequently (3) and Markov's inequality give
\[
 P(H,\,0\in G_-,\,\text{fewer than }k/2\text{ useful indices before }k)
 \le 4D+o(1).
 \tag{4}
\]
On each realization of \(H\) the very same root-profile argument as in §3 of the companion bounds the expected number of useful indices strictly before \(T\) by \(C_q n^2\). To check its hypotheses here: the static \(G_-\) is present for every step and has size \(\ge2\beta N\), a persistent edge has one-step probability at least \(1/(2de)\), and a useful set smaller than the stopping threshold has \(|S_i|/2\le |S_i\cap G_-|\le |G_-|/2\). Apply the companion's disconnected-set bound for sizes beyond the polylogarithmic cutoff, and one boundary edge below that cutoff. The concave integrated-profile argument then gives \(O(n^2)\) without a time-union bound. By (4),
\[
 P(H,\,0\in G_-,\,T>k)\le 4D+o(1)+C_q n^2/k .                            \tag{5}
\]

Still fix quenched data on \(H,\,0\in G_-\). The subprobability walker law at \(k\) from \(\{T\le k\}\) has density \(f_k\le1/\beta\) relative to uniform probability on \(G_+\). Indeed \(X_T\) is uniform on the stopping set conditional on its history and the fixed environmental path, and the subsequent bistochastic kernels keep this pointwise bound, since \(|G_+|\le N\). This is a fixed-environment calculation, not a Markov claim after conditioning on future random environments. Its forward density \(f_s\) for \(s\in[k,t]\) satisfies the same upper bound. Its constant mass is denoted by \(\alpha\). For variance over \(G_+\), minimization over constants, testing the mean of \(f_s\) over \(G_-\), gives
\[
 V_s=\operatorname{Var}_{u_{G_+}} f_s
 \le \frac{|G_-|}{|G_+|}\operatorname{Var}_{u_{G_-}} f_s
    +\beta^{-2}\frac{|G_+\setminus G_-|}{|G_+|}.
\]
By the static \(Cn^2\) Poincaré inequality on \(G_-\) from the companion, the first term is at most \(C_q n^2\) times the instantaneous Dirichlet form on \(G_+\), because all edges of \(G_-\) are open. The differential identity for the symmetric time-inhomogeneous heat equation \(V_s'=-2\mathcal E_s(f_s,f_s)\) holds a.e. Thus
\[
 V_t\le C_\beta e^{-c_q(t-k)/n^2}
       +\beta^{-2}|G_+\setminus G_-|/|G_+|.
 \tag{6}
\]
In particular the successful law is within \(V_t^{1/2}/2\) in total variation of \(\alpha u_{G_+}\). By (2), and \(|G_+|\ge \theta(q_0)N/2\) on \(H\) for large \(n\), the annealed average of this distance is at most \(C_p\sqrt{D+o(1)}+C_\beta e^{-c_q(t-k)/(2n^2)}\). Replacing the successful mass \(\alpha\) by 1 on \(H,\,0\in G_-\) costs at most (5) in total mass.

## 3. Averaging the giant and the point-mass obstruction

The subprobability measure
\[
 \sigma_n(y)=E[1_H1_{\{0\in G_-\}} u_{G_+}(y)]
\]
has \(\|\sigma_n-\theta(q)u\|_1\to0\). Indeed, replacing \(|G_+|^{-1}\) with \((\theta(Q)N)^{-1}\) has total \(L^1\) error at most \(E[1_H |1-|G_+|/(\theta(Q)N)|]\to0\); removing \(H\) in the resulting numerator has error \(o(1)\). For fixed radius \(r\) and \(n>4r\), membership of \(x\) in its giant at either parameter \(q,Q\) differs in probability from the local open arm \(\{x\leftrightarrow\partial B(x,r)\}\) by at most \(\theta_r-\theta+o(1)\), uniformly in \(x\): a macroscopic giant has such an arm, its membership probability tends to \(\theta\) by volume and translation invariance, and the arm has the same local law as on \(\mathbb Z^d\), where \(\theta_r\downarrow\theta\). The two arms rooted at 0 and \(y\) are independent at distance \(>2r+2\), because the coupled fields are independent across edges. Consequently for distant \(y\) the numerator \(P(0\in G_-,y\in G_+)\) differs from \(\theta(q)\theta(Q)\) by a uniform bound vanishing as first \(n\), then \(r\), tend to infinity. The exceptional \(O(r^d)\) near points have negligible total mass. This proves the claimed averaging without assuming that giant memberships themselves are independent.

Combine §2 with this mixture estimate. More explicitly, compare the successful subprobability to \(\sigma_n\) by (5)–(6); the original remaining nonnegative mass differs from \(1-\theta(q)\) by at most (5) plus \(o(1)\). At fixed \(q,Q\) this gives
\[
 \limsup D_n(t_n)\le 1-\theta(q)+C_p(\sqrt D+D)
\]
if \(t_n/n^2\to\infty,\ \mu t_n\to0\). The \(\sqrt D,D\) constants can be kept independent of \(q,Q\) near \(p\) by the fixed \(\beta,\theta(q_0)\), while the terms \(C_qn^2/t\) and \(e^{-c_qt/n^2}\) have already vanished at fixed \(q\). Let \(q\uparrow p,\ Q\downarrow p\) and use continuity of \(\theta\) at supercritical parameters. For example, right continuity follows from the decreasing finite-arm probabilities, and left continuity follows by coupling to a fixed supercritical \(q_0<p\): every member of the unique infinite \(p\)-cluster connects to the \(q_0\)-infinite cluster by a finite open \(p\)-path which almost surely is already open for some \(q<p\).

Conversely, if the upper graph of law \(Q\) has no arm from 0 to radius \(r\), the walker cannot leave \(B(0,r)\) at any time up to \(t\), as every actual edge is in that graph. Thus \(\liminf D_n(t_n)\ge1-\theta_r(Q)\), testing this fixed ball whose uniform mass goes to zero. Send \(r\uparrow\infty\), \(Q\downarrow p\). This proves (1).

Finally, if \(\varepsilon>1-\theta(p)\) and \(\mu_n n^2\to0\), choose \(q,Q\) close enough to \(p\) to make the static errors strictly smaller than the available margin, then set \(t=C n^2\) with \(C\) sufficiently large depending on those choices. The nonasymptotic remaining terms \(C_qn^2/k\) and \(C_\beta e^{-c_q(t-k)/(2n^2)}\) in (5)–(6) can be made smaller than that margin, and the sandwich exists since \(\mu_n t\to0\). This proves the \(O(n^2)\) upper bound, and the matching lower bound is their Theorem 1.7(i). For \(\varepsilon<1-\theta(p)\) use their Theorem 1.7(ii) and the companion. All comparisons use a single horizon at a time; monotonicity of the annealed marginal variation distance is not assumed.