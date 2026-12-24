# The complete-graph dynamical-percolation mixing profile at every fast refresh rate

Research draft, 19 December 2026. A fast-refresh counterpart to Sousi–Thomas (2018 preprint, 2020 publication), not a claim about their still-slow crossover. All total variations below are \(\sup_A |P(A)-Q(A)|\).

## 1. Statement and priority

On \(K_n\), each bond independently refreshes at rate \(\mu=\mu_n\) into Bernoulli \(p=\lambda/n\), with fixed \(\lambda>0\). The walk attempts at rate one, proposes a uniform label from all \(n\) (a self-proposal does nothing), and takes an edge exactly when open. Thus each open bond has jump rate \(1/n\), the convention in the published abstract of [Sousi–Thomas, pp. 2745–2747, Theorems 1.1–1.3](https://api.repository.cam.ac.uk/server/api/core/bitstreams/f6b899e6-e6bd-4f0d-abe7-b94016298cb2/content#page=2), DOI [10.1214/20-AIHP1057](https://doi.org/10.1214/20-AIHP1057). The introductory uniform-neighbor convention differs only by a deterministic time/rate rescaling. Let \(d_n(t)\) be the worst-initial-state joint distance to \(U_n\otimes \pi\), where \(U_n\) is uniform and \(\pi=\operatorname{Ber}(p)^{\otimes N}\), \(N=\binom n2\).

Let \(Q_t\) be the terminal environment law from the fully open initial state, so \(Q_t=\operatorname{Ber}(p+(1-p)e^{-\mu t})^{\otimes N}\), and \(L_t=dQ_t/d\pi\). If \(n\mu\to\infty\), then uniformly over all \(t\ge0\),
\[
\boxed{\quad d_n(t)=1-\mathbb E_\pi\min\{1,(1-e^{-pt})L_t\}+o(1).\quad} \tag{1}
\]
The graph initially open off a single isolated starting vertex attains this asymptotically (for very long times the all-open graph is also sufficient). This is a joint statement even at critical and subcritical \(\lambda\), not merely the position marginal and not a quenched walk result.

Put \(b_n=\frac1{2\mu}\log[N(1-p)/p]\). When \(\sigma_n=\exp[-\mu(t_n-b_n)]\to\sigma\in(0,\infty)\) and \(1-e^{-pt_n}\to w\), (1) has limit
\[
D(w,\sigma)=1-\mathbb E\min\{1,w\exp(\sigma Z-\sigma^2/2)\},\qquad Z\sim N(0,1).
\tag{2}
\]
For \(\sigma=0\) the limit is \(1-w\), and for \(\sigma=\infty\) it is \(1\). These assertions include \(w=0\). In particular:
* If \(n\mu/\log n\to0\) but \(n\mu\to\infty\), there is joint cutoff centered at \(b_n\), window \(1/\mu\) and profile \(2\Phi(e^{-z}/2)-1\) at \(b_n+z/\mu\).
* If \(n\mu/\log n\to c\in(0,\infty)\), then \(d_n(sn)\to1\) for \(0<s<3/(2c)\), and \(d_n(sn)\to e^{-\lambda s}\) for \(s>3/(2c)\). At \(b_n+z/\mu\) the profile is \(D(1-e^{-3\lambda/(2c)},e^{-z})\); this tends to the strictly positive plateau \(e^{-3\lambda/(2c)}\) as \(z\to+\infty\). For all fixed \(\varepsilon\in(0,1)\), \(t_{\rm mix}(\varepsilon)/n\to\max\{3/(2c),\,\lambda^{-1}\log(1/\varepsilon)\}\). Above the plateau, the next term is \(z_\varepsilon/\mu\) after \(b_n\), where the window profile at \(z_\varepsilon\) is \(\varepsilon\). There is no joint cutoff in this regime.
* If \(n\mu/\log n\to\infty\), \(d_n(sn)\to e^{-\lambda s}\) at every \(s>0\), again without cutoff.

Sousi–Thomas Theorem 1.1 proved joint cutoff for \(\lambda>1\) and \(\mu\le n^{-1}(\log n)^{-20}\); Theorem 1.3 treats the averaged position, not joint distance, and its upper bound requires \(\mu\le C_\lambda/n\). Their Proposition 5.2 is the prior **environment-only** cutoff with window order \(1/\mu\); it does not yield (1), which includes a nonvanishing walker contribution. The authors did not optimize their refresh-rate range (p. 2746). This result addresses the opposite \(n\mu\to\infty\) range; it does not claim their source poses a specific fast-profile conjecture, nor prove what happens for bounded \(n\mu\). A targeted literature and campaign-index search found no matching fast-refresh joint profile. For comparison, [Avena et al., *Mixing of fast random walks on dynamic random permutations*](https://doi.org/10.1007/s00440-025-01375-8) studies instantaneously equilibrating walkers on cycles of evolving permutations, not independent bond refreshes or the joint chain here.

## 2. Coupling by deferred refresh marks

Fix a deterministic starting state \((x,\eta)\), a horizon \(T\), and sample the independent Poisson bond-clock schedules and independent rate-one proposal times with labels \(Y_i\in[n]\). Sample an iid \(\operatorname{Ber}(p)\) coin \(B_i\) at each proposal, and a separate independent \(\operatorname{Ber}(p)\) clock-end mark \(W_e\) for each bond. At time \(T\), the approximate process uses exact terminal environment: \(W_e\) if \(e\) has refreshed by \(T\), and \(\eta(e)\) otherwise.

The first reference walk \(X^0\) ignores outcome persistence *after* a refresh, using \(B_i\) for a proposal of a bond that has refreshed at least once by then. Before its first refresh use its deterministic initial status; a self-proposal is null. \(X^0\) is causal in all clocks, labels and proposal coins; in particular it has no access to the \(W_e\)'s. Conditional on the entire clock schedules, proposal times and proposal labels, fill the true environment's refresh marks in reference query order: for every nonterminal refreshed interval queried by \(X^0\), its mark is the \(B_i\) of the first such query; for the terminal refreshed interval of every bond use \(W_e\); fill all other marks independently. The conditional law of all marks is product Bernoulli. This follows by deferred decisions: the decision to query a new nonterminal interval is made before seeing \(B_i\); unused coins at repeated, initial, self and terminal queries are independent auxiliary randomness. The terminal table is independent of the reference. Thus using these refresh marks for the true walk with the same proposal clock/labels gives the correct law even if the two walks diverge. Until first divergence they query the same bond.

Disagreement is possible at two sources. For a terminal refreshed interval queried at \(S_i\le T\), \(B_i\ne W_{e_i}\) costs at most \(2p\); the event this is the terminal interval requires no further refresh of \(e_i\) before \(T\), with conditional probability \(e^{-\mu(T-S_i)}\) given the causal past, selected bond and proposal coin. Summing with Poisson rate one gives at most \(2p/\mu\).

For repeated queries to a single nonterminal refresh interval, charge every pair \(i<j\) in the same interval for which \(B_i=1\) or \(B_j=1\); a mismatch with the first mark is covered by this count. We can drop the nonterminal and prior-refresh restrictions in the upper bound. After query \(i\) to \(e_i\), its next refresh has independent residual mean \(1/\mu\), even given the entire causal past through that proposal. Until that next refresh, a later proposal can query \(e_i\) only if the walker is at an endpoint and chooses the other one, with conditional rate at most \(1/n\). The count with \(B_j=1\) has compensator bounded by \(p/n\); for \(B_i=1\) first take the same \(1/n\) bound conditional on \(B_i\), then average the independent \(p\) at query \(i\). Expected charges per potential query are at most \(2p/(n\mu)\). The expected number of query times is \(T\). These estimates do not condition on future clock schedules: only the mark representation does. The coupling aligns the true terminal environment exactly and the walks except with probability at most \(2p/\mu+2pT/(n\mu)\).

Next modify \(X^0\) to \(\widetilde X\) by using a coin-one proposal to reset to \(Y_i\) even if an initially closed edge is still unresolved (unrefreshed). If the coin is zero, use only initially open unrefreshed edges. These rules agree with \(X^0\) otherwise. At time \(s\) the fraction of unresolved edges in any incoming row is dominated by \(n^{-1}\max_v M_v(s)\), where each \(M_v(s)\) individually has law \(\operatorname{Bin}(n-1,e^{-\mu s})\). Dependence between rows is immaterial: Hoeffding and a union bound, integrated over the deviation, give
\[
n^{-1}\mathbb E\max_v M_v(s)\le e^{-\mu s}+C\sqrt{\log(n+1)/n}.
\]
Thus the additional error is at most \(p/\mu+CpT\sqrt{\log(n+1)/n}\). In summary there is a uniform (in deterministic initial state) coupling, even of the walk path up to \(T\) jointly with the terminal environment, with error
\[
C\left[\frac{p}{\mu}+\frac{pT}{n\mu}
+pT\sqrt{\frac{\log(n+1)}{n}}\right].
\tag{3}
\]

Conditional on all bond refresh schedules, all proposal times and the list of binary proposal coins (but not the proposed labels), each coin-one transition sends the walk to an independent uniform label, and each other transition is bistochastic. In fact the latter has symmetric off-diagonals equal to \(1/n\) on the unrefreshed initially open graph. So once any reset occurs, \(\widetilde X_T\) is uniform even under that conditioning; the \(W_e\)'s stay independent of the walk labels. The probability of no reset is \(a_T=e^{-pT}\), independent of the environment clock schedules and terminal marks before conditioning on proposal times. Hence the reference joint law is
\[
(1-a_T)\,U_n\otimes Q_T^\eta+a_T R_T^\eta,
\tag{4}
\]
where \(Q_T^\eta\) is the authentic environment marginal from \(\eta\) and \(R_T^\eta\) is a probability law whose environment marginal is also \(Q_T^\eta\). If \(x\) is initially isolated, on no reset the reference walk never leaves \(x\), so \(R_T^\eta=\delta_x\otimes Q_T^\eta\).

## 3. Exact worst-state comparison and the uniform long-time splice

For a fixed \(0\le w\le1\), define \(F_w(Q)=1-\sum_\xi \min\{\pi(\xi),wQ(\xi)\}\), the complement of weighted overlap. From (4), reference TV is at most \(F_{1-a_T}(Q_T^\eta)\), and when \(x\) is isolated it differs from this upper bound by at most \(1/n\): any additional shared mass due to the component at \(x\) is bounded by the stationary mass of that row. The same functional is nonincreasing under any stochastic kernel preserving \(\pi\), by concavity of \(\min(1,r)\) or overlap contraction, and is Lipschitz in \(w\) with constant 1 and in \(Q\) with constant at most \(2w\) in total variation.

For large \(n\), \(p\le1/2\). The bond kernel \(K(0,1)=p/(1-p),\,K(1,1)=0\) preserves \(\operatorname{Ber}(p)\) and sends \(\operatorname{Ber}(p+(1-p)e^{-\mu T})\) to \(\operatorname{Ber}(p(1-e^{-\mu T}))\). Apply it just to the initially closed bonds of any prescribed initial environment. This produces \(Q_T^\eta\) from \(Q_T\) by a \(\pi\)-preserving kernel. Thus \(F_w(Q_T)\) is a sharp candidate upper bound independent of the initial graph.

For the matching lower bound let \(\eta^\star\) be the graph with just the star at \(x\) deleted from the fully open graph. Write \(u=e^{-\mu T}\). When \(u\le n^{-5/4}\), only the \(n-1\) deleted-star coordinates differ between \(Q_T^{\eta^\star}\) and \(Q_T\), and their Bernoulli parameters differ by \(u\). Both parameters and their complements are bounded below by \(c_\lambda/n\) and \(1/2\), respectively. The product \(\chi^2\) bound gives \(\|Q_T^{\eta^\star}-Q_T\|_{\rm TV}\le C_\lambda nu=o(1)\). When \(u>n^{-5/4}\), test only the edge count in the \(\binom{n-1}{2}\) off-star bonds, initially open for both \(\eta^\star\) and the all-open state. The midpoint between the equilibrium and alternative means gives both testing errors \(O_\lambda((p+u)/(n^2u^2))=o(1)\) by Chebyshev, uniformly in this range. So \(F_w(Q_T^{\eta^\star})=1-o(1)=F_w(Q_T)+o(1)\), uniformly in \(w\in[0,1]\). This also covers \(T=0\).

Choose \(L_n\to\infty\) with \(L_n=o(n\mu)\) and \(L_n\sqrt{\log(n+1)/n}\to0\). Equation (3) is \(o(1)\) uniformly over \(T\le T_n=nL_n\). The upper and isolated-start lower bounds just proved yield (1) there. For \(T>T_n\) apply the same coupling over the **last** \(T_n\)-window conditionally on the entire state at its beginning, exploiting the uniformity of (3). The reset-free mass \(e^{-pT_n}\to0\); averaging (4) over the random starting state produces joint distance \(o(1)\) from \(U_n\otimes Q_T^\eta\), since the averaged terminal environment marginal is exactly \(Q_T^\eta\). The worst environment TV is from the all-open initial state by the same bond-kernel argument; the deleted-star variant differs by \(o(1)\) in TV distance to stationarity by the comparisons above. Finally \(F_1(Q_T)\) differs from \(F_{1-a_T}(Q_T)\) by at most \(a_T\le e^{-pT_n}\), establishing (1) for every \(T\).

## 4. Likelihood limit and mixing regimes

Under \(\pi\), the count \(Z_n\) of open edges is \(\operatorname{Bin}(N,p)\). With \(\Delta=(1-p)u\), \(u=e^{-\mu t_n}\), its log likelihood ratio is
\[
Z_n\log(1+\Delta/p)+(N-Z_n)\log(1-u).
\]
Since \(Np\to\infty\), when \(\sigma_n=\sqrt{N(1-p)/p}\,u\) is bounded, both relative perturbations tend to zero. Taylor expansion gives
\[
\log L_{t_n}
=\sigma_n\frac{Z_n-Np}{\sqrt{Np(1-p)}}-\frac12\sigma_n^2+o_{\pi}(1).
\]
Indeed the linear mean cancels, the quadratic mean is exactly \(-\sigma_n^2/2\), the order-two fluctuation is \(O_{\pi}((Np)^{-1/2})\) on bounded \(\sigma_n\), and the third-order expectation is \(O((Np)^{-1/2})\). The ordinary binomial CLT and the bounded continuous overlap test prove (2), including \(\sigma=0\). For \(\sigma_n\to\infty\) the same edge-count Chebyshev test as above works since \(\sqrt N u/\sqrt{p+u}\to\infty\), splitting at \(u=p\); the overlap tends to zero for all \(w\).

For \(\sigma>0,w>0\), put \(k=(\sigma^2/2-\log w)/\sigma\). Then \(D(w,\sigma)=\Phi(k)-w\Phi(k-\sigma)\); its \(\sigma\)-derivative is \(\phi(k)>0\) since \(\phi(k)=w\phi(k-\sigma)\). This yields the exact quantile in the window strictly above the plateau. The macroscopic claims follow from \(b_n\sim(3/2)\log n/\mu\), \(\mu n/\log n\) and \(p=\lambda/n\). For the possible boundary \(\varepsilon=e^{-3\lambda/(2c)}\), monotone TV and the fixed-\(s\) conclusions on either side give the stated leading ratio without an additive second-term claim. In the slow end of the covered regime (where \(b_n/n\to\infty\)), \(1-e^{-p(b_n+z/\mu)}\to1\) and the graph profile is the joint one.
