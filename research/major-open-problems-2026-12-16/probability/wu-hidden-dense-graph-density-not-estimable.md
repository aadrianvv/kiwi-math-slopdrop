# A hidden dense graph is invisible in total variation to fixed-time diffusion observations

Research draft, 18 December 2026; independently checked within the project, not externally refereed. [Wu (2019), Problem 3, printed p. 317](https://pubsonline.informs.org/doi/pdf/10.1287/stsy.2019.0049#page=3) asks for a consistent estimator of the fixed Erdős–Rényi edge probability from all labeled particle paths on \([0,T]\) in his model (4). With the graph hidden, no such estimator exists. In fact the entire annealed path law approaches the complete-graph law, with a quantitative bound. The claim does not concern estimation from observed edges, a quenched known graph, or the sparse-graph CLT in Problems 1–2.

## 1. Statement

Fix \(d\), a bounded Lipschitz interaction \(b:\mathbb R^d\times\mathbb R^d\to\mathbb R^d\), and a bounded time horizon \(T\). Let a symmetric graph \(G\) have independent Bernoulli\((p)\) upper-triangular edges \(A_{ij}\), and \(A_{ii}=1\). Set \(D_i=\sum_j A_{ij}\). Define the graph drift and the complete-graph drift by
\[
 B^G_i(x)=D_i^{-1}\sum_j A_{ij}b(x_i,x_j),
 \qquad B^*_i(x)=n^{-1}\sum_j b(x_i,x_j).
\]
Let \(P_G\) and \(Q\) denote the full paths with respective drifts \(B^G,B^*\) and independent standard Brownian noises. Use the same fixed initial condition as in Wu, or any common graph-independent initial law independent of the noises. The annealed law is \(P_p=\int P_G\,\mu_p(dG)\), where \(\mu_p\) is the independent edge prior. For any \(p_0>0\) there is a finite constant uniform in \(p\in[p_0,1]\) and the graph-independent initial law such that
\[
 D_{\rm KL}(P_p\|Q)\le \frac{C_{p_0,d,b,T}}{n}.
 \tag{1}
\]
Consequently the \(P_p\)'s for any two distinct fixed positive probabilities have total variation distance \(O(n^{-1/2})\). A consistent estimator at both would yield a separating test (e.g. threshold the estimated probability between the alternatives), contrary to this bound. In particular the negative answer holds even if the statistician knows \(b\) and the initial law, and sees every label and the whole continuous path of each particle. If the graph itself were revealed, its empirical edge frequency would of course estimate \(p\).

## 2. The prior distribution of a single drift row

For a deterministic configuration \(x\), let \(B_i^G(x)\) be the random vector under the **unconditioned** graph prior. Uniformly in \(x,i,n\) and \(p\ge p_0\), it satisfies
\[
 \big\|\mathbb E_{\mu_p}B_i^G(x)-B_i^*(x)\big\|\le C/n,\qquad
 \log\mathbb E_{\mu_p}\exp\{s\,u\cdot(B_i^G(x)-\mathbb E_{\mu_p}B_i^G(x))\}
       \le C s^2/n
 \tag{2}
\]
for every unit vector \(u\) and real \(s\). For the mean, conditional on the degree \(1+K\), \(K\sim\mathrm{Bin}(n-1,p)\), the off-diagonal neighbors are a uniform subset. The self term has prior weight
\[
 \mathbb E\frac1{1+K}=\int_0^1(1-p+pt)^{n-1}\,dt
 =\frac{1-(1-p)^n}{np}.
\]
The full mean differs from \(B_i^*(x)\) by the difference of this weight and \(1/n\) times the difference between the self value and the off-diagonal mean. For \(n=1\) the drifts coincide.

For the exponential bound write \(s_j=u\cdot[b(x_i,x_j)-B_i^*(x)]\), \(S=\sum_j A_{ij}s_j\). Replacing \(S/D_i\) by \(S/\max(D_i,pn/2)\) gives a function of the \(n-1\) independent incident edges with bounded differences \(C/n\), since changing one edge alters the numerator by at most \(2\|b\|_\infty\), the denominator by at most one, and the numerator's absolute value is at most \(2\|b\|_\infty D_i\). The centered trimmed quantity satisfies (2) by the bounded-differences exponential inequality. Its discrepancy from the untrimmed quantity is bounded and supported on \(D_i<pn/2\), an event of probability \(O(e^{-c n})\). A bounded variable \(U\) supported on such an event has centered subgaussian scale \(C/\sqrt n\): symmetrize with \(U'\), so \(S'=U-U'\) is symmetric, bounded, and zero outside an event of exponentially small probability. For suitable \(a^2=C/n\), \(\mathbb E e^{S'^2/a^2}\le3\), giving \(\mathbb E(S')^{2j}\le3j!a^{2j}\). Expand the hyperbolic cosine and use \((2j)!\ge(j!)^2\) to get \(\mathbb E e^{sS'}\le e^{3a^2s^2}\); Jensen gives the same bound for \(U-\mathbb EU\). Combining the centered trimmed term and centered discrepancy by Cauchy–Schwarz proves (2). In particular \(\mathbb E_{\mu_p}\|B_i^G(x)-B_i^*(x)\|^2\le C/n\).

## 3. The path contains only bounded total information about the whole graph

Let \(X^G\) be the graph process and \(Z\) the complete-graph process driven by the same Brownian vector and the same initial state. The graph is independent of \(Z\). On the graph event \(E=\{\min_i D_i\ge pn/2\}\), the row stochastic matrix \((A_{ij}/D_i)\) has column sums at most \(2/p_0\), so its Euclidean operator norm is at most \(\sqrt{2/p_0}\). Applying the Lipschitz bound for \(b\) in its two arguments then gives a uniform Lipschitz bound on \(B^G\) for the unnormalized Euclidean norm on \((\mathbb R^d)^n\); \(B^*\) has the same property. For \(\delta_G=B^G-B^*\), the common-noise difference obeys, on \(E\),
\[
 \|X^G(t)-Z(t)\|
 \le C\int_0^t\|X^G(s)-Z(s)\|\,ds +\int_0^t\|\delta_G(Z(s))\|\,ds .
\]
Gronwall and Cauchy–Schwarz bound \(\int_0^T\|\delta_G(X^G(s))\|^2ds\) by \(C_T\int_0^T\|\delta_G(Z(s))\|^2ds\) on \(E\). Conditional on \(Z(s)\), the prior row-square bound from (2) controls the expected sum of \(n\) squared row discrepancies by a constant. On \(E^c\) we instead have \(\|\delta_G(X^G)\|^2\le4n\|b\|_\infty^2\) and \(\mathbb P(E^c)\le C n e^{-cn}\). No initial-position moment assumption is involved. In all,
\[
 \mathbb E_{G,X^G}\int_0^T\|\delta_G(X^G(s))\|^2\,ds\le C_T .
 \tag{3}
\]
For each graph, the true and full-graph drifts are bounded, and have the same initial law and standard diffusion coefficient, so Girsanov gives \(D_{\rm KL}(P_G\|Q)=\tfrac12\mathbb E_{P_G}\int_0^T\|\delta_G(X(s))\|^2ds\). The joint entropy chain rule yields
\[
 I(G;X_{[0,T]})+D_{\rm KL}(P_p\|Q)
   =\mathbb E_{\mu_p} D_{\rm KL}(P_G\|Q)\le C_T .
 \tag{4}
\]
The good-degree event is used only for this estimate. In particular the prior for the posterior calculation below is still independent across edges.

## 4. A factor \(1/n\) from posterior star entropies

Let \(\mathcal F^X_{t-}\) be the observation past at \(t\). Write \(\pi_t\) for the conditional whole-graph law given \(\mathcal F^X_{t-}\), and \(\pi_{i,t},\mu_{p,i}\) for its and the prior's incident-star marginals at vertex \(i\) (the self-loop is deterministic and omitted). For any posterior graph law \(\pi\) the independent prior gives
\[
 \sum_i D_{\rm KL}(\pi_i\|\mu_{p,i})\le 2 D_{\rm KL}(\pi\|\mu_p).
 \tag{5}
\]
Indeed order all edges and write each marginal entropy as a chain of conditional edge entropies. Replacing past edges inside that star by all past edges can only increase each conditional entropy relative to that edge's fixed prior, by convexity of KL. Upon summing, each undirected edge appears in precisely two stars.

For a fixed row and deterministic \(x\), the variational entropy inequality and (2), optimizing the exponential parameter \(s\), give
\[
 \left\|\mathbb E_{\pi_i}B_i^G(x)-\mathbb E_{\mu_{p,i}}B_i^G(x)\right\|^2
   \le \frac{C}{n}D_{\rm KL}(\pi_i\|\mu_{p,i}).
 \tag{6}
\]
Choose the direction of the displayed difference in (2); the bound is uniform in the direction. The variable \(B_i^G(x)\) depends only on its star even with its random normalizer. Since \(X_t\) is continuous and measurable from the observation past for \(t>0\), we may apply (6) at \(x=X_t\) and \(\pi_i=\pi_{i,t}\). Let \(\widehat\delta(t)=\mathbb E[\delta_G(X_t)\mid\mathcal F^X_{t-}]\), in a predictable version with respect to time times probability. Using also the \(O(n^{-1})\) prior mean error per row in (2) gives, by (5),
\[
 \mathbb E\|\widehat\delta(t)\|^2
  \le \frac{C}{n}\left(1+\mathbb E D_{\rm KL}(\pi_t\|\mu_p)\right)
  \le C_T/n.
 \tag{7}
\]
The last entropy expectation is \(I(G;\mathcal F^X_{t-})\le I(G;X_{[0,T]})\).

In the observation filtration the canonical path has drift \(B^*(X_t)+\widehat\delta(t)\). Indeed subtracting its integrated drift gives a continuous martingale by the conditional projection of the graph-dependent drift, and the quadratic covariations are the identity times \(t\), so it is a standard Brownian vector in this filtration. Apply the reverse Girsanov density with integrand \(-\widehat\delta\) to that Brownian vector **under the observed law** \(P_p\). It is a true martingale since all drifts are bounded for fixed \(n\). The transformed process solves the complete-graph SDE with the same initial law (the change-of-measure density has conditional mean one at time zero), and therefore has law \(Q\) by weak uniqueness. Taking the \(P_p\)-expectation of the log density ratio gives
\[
 D_{\rm KL}(P_p\|Q)=\frac12\mathbb E_{P_p}\int_0^T\|\widehat\delta(t)\|^2\,dt .
\]
This and (7) prove (1). More generally the estimates from the Gronwall step can be taken polynomial in \(1+T\) times \(e^{C T}\), with \(C\) depending only on \(p_0,b,d\); hence the same proof gives vanishing KL for \(T=T_n=o(\log n)\). This is a sufficient indistinguishability regime, not a claim about the sharp growing-horizon threshold.

## 5. Prior scope

[Bhamidi–Budhiraja–Wu](https://doi.org/10.1016/j.spa.2018.07.007) and the results cited in [Wu's original note](https://pubsonline.informs.org/doi/pdf/10.1287/stsy.2019.0049) establish empirical-measure limits on dense random graphs. Coincidence of empirical LLNs or CLTs does not assert coincidence of laws for the entire labeled path experiment. [Chevallier–Löcherbach–Ost, Ann. Statist. 54(2), 2026](https://doi.org/10.1214/25-AOS2592) do estimate a hidden connection probability from time series for a different, discrete binary graphical model: their equation (1) uses a fixed \(1/N\) scaling, not normalization by random degree, and their statistical guarantee (e.g. the \(\sqrt N/T\) term in Theorem 2.1) involves a growing observation horizon. The present result is for Wu's graph-normalized Brownian model as printed and does not dispute those positive results. A targeted search did not locate an exact prior for the annealed full-path KL bound.
