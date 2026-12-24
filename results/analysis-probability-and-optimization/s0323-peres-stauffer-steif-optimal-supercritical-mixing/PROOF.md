# Optimal mixing on supercritical dynamical percolation

On the discrete torus \(\mathbb T_n^d\), \(d\ge2\), let each edge refresh independently at rate \(0<\mu\le1\) to Bernoulli \(p\), with fixed \(p_c(\mathbb Z^d)<p<1\). The walk attempts a uniformly chosen neighbor at rate one and crosses just if that edge is open. Write \(Z_t=(X_t,\eta_t)\), \(\nu=u\times\pi_p\) for its reversible stationary law, \(N=n^d\), and \(\theta(p)\) for the infinite-cluster density.

**Theorem.** For every fixed \(0<\varepsilon<1\) there is a constant \(C=C(d,p,\varepsilon)\), uniform in \(n\) large and \(\mu\), such that:
1. From any deterministic walker position and stationary independent environment, the joint law is \(\varepsilon\)-close to \(\nu\) at time \(C(n^2+1/\mu)\) and thereafter. Consequently, in the exact annealed walker convention of Peres–Stauffer–Steif, \(T_{\mathrm{mix}}^{\mathrm{RW}}(\varepsilon)\asymp n^2+1/\mu\) whenever \(0<\varepsilon<1-\theta(p)\).
2. The full joint chain from the worst deterministic state has mixing time \(\asymp n^2+\mu^{-1}\log n\), for each fixed \(\varepsilon\in(0,1)\). Its relaxation time is \(\asymp n^2+\mu^{-1}\).

This proves the annealed supercritical conjecture stated after [Peres–Stauffer–Steif, Theorem 1.7 and Remark 1.8](https://arxiv.org/pdf/1308.6193#page=4), using their matching lower bound and their explicit accuracy restriction. [Peres–Sousi–Steif 2020, Theorems 1.3 and 1.6](https://link.springer.com/article/10.1007/s00440-019-00927-z) obtained quenched polylogarithmic bounds at deterministic times under \(\theta>1/2\), and at randomized stopping times for all \(p>p_c\). [Hermon–Sousi](https://arxiv.org/abs/1902.02770) gave general comparisons of order \(n^2/\mu\) on the torus. [Gu–Jiang–Peres–Shi–Wu–Yang, §§3.1–3.3](https://arxiv.org/pdf/2407.15162#page=16) already use stationary environment as seen from the walker, evolving sets, the large/small connected-piece split, and integrated profile growth for the sharp whole-lattice mean-square displacement; these are credited, not new ingredients in themselves. The finite-torus novelty here is the high-probability occupation transfer, the bounded joint density at a deterministic time from a macroscopic evolving-set hit, and the sharp joint Poincaré comparison that finishes mixing. No quenched mixing theorem or sharp worst-start **walker-only** upper/lower equivalence is asserted.

## Prior work and exact novelty

Yan Ru Pei, [*Quenched mixing of random walk on supercritical dynamical percolation for every p > pc*](https://doi.org/10.5281/zenodo.25003968), 9 December 2026, already established a quenched mixing bound up to polylogarithmic factors for all supercritical parameters, including the bounded-density evolving-set entrance and bistochastic propagation mechanism. We do not claim priority for that mechanism. The distinct claims here are the sharp annealed order, stationary-occupation argument, joint spectral gap, and the companion TV plateau. No sharp quenched bound is asserted.

## 1. The static giant and the joint gap

At any fixed \(q>p_c\), the torus Bernoulli-\(q\) graph has with probability \(1-o(1)\) a unique giant \(G\) of size at least \(bN\) for some \(b=b(q)>0\), no other component that large, and
\[
 |\partial_G U|\ge c|U|^{1-1/d}
 \quad\text{for all connected }U\subset G,\quad
 L_n\le |U|\le |G|/2,\qquad L_n=C(\log n)^{d/(d-1)} .
 \tag{1}
\]
Here and below \(\partial_G\) counts open boundary edges (a vertex-boundary version gives the same lower bound). These are the torus statements [Peres–Sousi–Steif Lemma 3.1, Proposition 3.3, Theorem 6.1](https://link.springer.com/article/10.1007/s00440-019-00927-z); the connected isoperimetric input is attributed there to [Pete, Corollary 1.4](https://arxiv.org/pdf/math/0702474v4#page=4), which in its original statement is for a box. Call a configuration good if it has all the displayed properties. This choice, including the requirement of uniqueness of the macroscopic component, is translation invariant. We use only the \(o(1)\) exceptional probability.

Deterministically on a good configuration, the same lower bound with a smaller constant holds for arbitrary \(U\subset G\) with \(L_n^d\le |U|\le |G|/2\). Split \(U\) into its induced open connected pieces. If the pieces of size at least \(L_n\) have half the mass, summing (1) gives at least \(c|U|^{1-1/d}\). Otherwise at least \(|U|/(2L_n)\ge |U|^{1-1/d}/2\) smaller pieces each have a boundary edge since \(G\) is connected. This is the split of Gu et al. (Corollary 3.7) applied to (1). For smaller nonempty proper sets one still has one boundary edge. Thus every cut up to half the giant has conductance \(\ge c/n\): for large sets use \(|U|^{-1/d}\ge n^{-1}\), and for small ones \(L_n^{-d}\gg n^{-1}\). Cheeger's inequality for the symmetric attempted walk restricted to \(G\) implies on good configurations
\[
 \sum_{x\in G}(f(x)-f_G)^2\le C n^2
       \sum_{\{x,y\}\in E(G)}(f(x)-f(y))^2.                               \tag{2}
\]

Apply this static result at \(q=p\). Let \(F=f(x,\eta)\) be a mean-zero joint function under \(\nu\), \(\bar f(x)=E_{\pi_p}f(x,\eta)\), and \(V=E_u\operatorname{Var}_{\pi_p}(f(x,\eta))\). The environment part of the joint Dirichlet form is at least \(\mu V\) by the product-refresh Poincaré inequality. For every pair \(x,y\), uniformly for \(n\) large,
\[
 P_{\pi_p}(\eta\text{ good},\ x,y\in G)\ge c_0>0 .                        \tag{3}
\]
Indeed the events that the cluster of \(x\), respectively \(y\), has mass at least \(bN\) are increasing, and by translation invariance have probability at least \(b(1-o(1))\). Use Harris association and remove the bad configurations. Thus
\[
 c_0\|\bar f\|_{L^2(u)}^2
 \le E_{\pi_p}\left[1_{\{\mathrm{good}\}}\frac{1}{N}
                  \sum_{x\in G}(\bar f(x)-\bar f_G)^2\right].
\]
This follows from the pairwise variance identity on \(G\), \(|G|\le N\), and the mean-zero property of \(\bar f\). The right side is at most \(2V+C n^2\mathcal E_{\mathrm{walk}}(f,f)\): use \(f_G\) as comparison constant in the sum, then (2), and average over \(\eta\). Therefore
\[
 \operatorname{Var}_\nu f\le C(n^2+1/\mu)\mathcal E_{\mathrm{joint}}(f,f). \tag{4}
\]
For the opposite gap bound, a function of one environment bit has Rayleigh quotient \(\mu\), and a spatial Fourier cosine independent of \(\eta\) has quotient at most \(C n^{-2}\). This proves the relaxation assertion and gives the \(L^2\) contraction used below.

## 2. Many useful evolving-set steps from stationary environment

Fix \(p_0\in(p_c,p)\). Choose once and for all a block length \(h\in(0,1]\) sufficiently small that \(p e^{-(1-p)h}\ge p_0\). Sample the walk at times \(ih\). Denote by \(G_i\) the giant of the graph of persistent edges over \([ih,(i+1)h]\), thinned as follows: keep an edge that is open throughout that block independently with additional probability \(p_0/[p e^{-\mu(1-p)h}]\), using independent auxiliary coins for each edge and each block. Under a stationary environment each one-block thinned graph has exactly product Bernoulli \(p_0\) law, since persistent openness has probability \(p e^{-\mu(1-p)h}\); different blocks need not be independent.

Condition on the environment trajectory and auxiliary thinning coins. The walk has doubly stochastic one-step kernels \(P_i\) (uniform measure is invariant for each instantaneous symmetric generator and their propagators). Each satisfies \(P_i(x,x)\ge e^{-h}\); for any persistent edge \(xy\), \(P_i(x,y)\ge h e^{-h}/(2d)\) by a single attempted jump. Couple the walk to the size-biased evolving sets \(S_i\), initially \(S_0=\{X_0\}\), as in [Diaconis–Fill, inhomogeneous version in Peres–Sousi–Steif §2](https://link.springer.com/article/10.1007/s00440-019-00927-z). Explicitly, the unweighted evolving set from \(S\) has kernel \(K_i\) given by taking all \(y\) with \(q_y=\sum_{x\in S}P_i(x,y)\ge U\), \(U\) uniform. First make the actual walk step \(X_{i+1}=y\), then sample the set transition according to \(K_i(S,S')1_{\{y\in S'\}}/q_y\) (the denominator is positive on the sampled event). Induction gives conditional uniformity of \(X_i\) given the set history, and the set kernel is \((|S'|/|S|)K_i(S,S')\). In the unconditioned process the sampling can be performed at the end of each block, so is adapted to the joint past; it does not read later environment increments. The walk marginal transition given the past of its coupling with the sets is its original Markov transition once the needed environment is fixed.

Let \(B_i\) indicate that the thinned persistent configuration in block \(i\) is good at parameter \(p_0\) and \(X_{ih}\) belongs to its giant. The environment as seen from the walker \(\omega_s=\tau_{X_s}\eta_s\) is a reversible Markov chain with stationary law \(\pi_p\) and spectral gap at least \(\mu\). Indeed its generator is the independent product refresh plus the shifts corresponding to walker jumps, and the latter is reversible under translation invariance and equality of the reversed edge weights. Starting at \(\delta_x\times\pi_p\) gives \(\omega_0\sim\pi_p\). If \(\mathcal F_i\) is the joint past through \(ih\) (before block \(i\) coins), the conditional mean of \(B_i\) is \(g(\omega_{ih})\) for a \([0,1]\)-valued function \(g\): future environmental clocks and thinning coins from there are fresh and the event is translation equivariant. Its stationary expectation is at least a constant \(b_0>0\) for \(n\) large, since the thinned static graph is Bernoulli \(p_0\) and a good giant has mass at least \(bN\). The differences \(B_i-g(\omega_{ih})\) are martingale differences adapted at block ends and have variance sum at most \(k\) for \(k\) blocks. Also the stationary spectral-gap covariance bound gives \(\operatorname{Var}\sum_{i<k}g(\omega_{ih})\le C k/\mu\), since \(h\) is fixed. It follows that
\[
 P\left(\sum_{i<k}B_i<b_0 k/2\right)\le C/(\mu k).                        \tag{5}
\]

For \(0<\kappa<b_0/4\), call block \(i\) useful if its thinned graph is good and \(|S_i\cap G_i|\ge\kappa |S_i|\). Conditional on the fixed environment and coins and the set history, the probability of \(B_i\) in a nonuseful block is at most \(\kappa\), by uniformity of \(X_i\) on \(S_i\) (it is zero if the graph is not good). Markov's inequality and (5) imply
\[
 P(\#\{\text{useful blocks before }k\}<b_0 k/4)
 \le C/(\mu k)+4\kappa/b_0.                                               \tag{6}
\]
This does not assume either an independent sequence of giants or independent walker positions.

## 3. Macroscopic set size at the sharp clock scale

Set \(0<\beta<\min(b(p_0)/2,1/2)\), and let \(T=\inf\{i: |S_i|\ge\beta N\}\). For a useful block before \(T\), the set \(U=S_i\cap G_i\) has size between \(\kappa |S_i|\) and \(|G_i|/2\). Its boundary edges in \(G_i\) provide actual one-step flow across \(S_i\), by persistence. There is a cutoff \(M_n=\lceil \kappa^{-1} L_n^d\rceil\) such that the conductance
\[
 \Phi_i(S)=|S|^{-1}\sum_{x\in S,y\notin S}P_i(x,y)
\]
is at least \(c |S_i|^{-1/d}\) when \(|S_i|\ge M_n\), and at least \(c/|S_i|\) otherwise, on such blocks; use (1) with the disconnected extension in the first case and one boundary edge in the second.

Write \(W_i=|S_i|^{-1/2}\in[N^{-1/2},1]\). For fixed environment and coins, it is a supermartingale, by size bias and Jensen applied to the unweighted size martingale. The [Morris–Peres root-profile inequality, Lemma 10](https://arxiv.org/pdf/math/0305349#page=11) (also Peres–Sousi–Steif Lemma 2.1) gives
\[
 E(W_{i+1}\mid S_0,\dots,S_i)\le W_i(1-c\,\psi(W_i))
 \quad\text{on useful blocks before }T,\qquad
 \psi(w)=\min(w^{4/d},M_n^{-2}).
\]
Its holding-probability hypothesis is satisfied by \(e^{-h}\), and its kernel need not be reversible. The bound just uses the indicated conductance at \(S_i\), not a lower bound for all cuts at that block.

Now take the nonnegative increasing concave function
\[
 J(w)=\int_{N^{-1/2}}^w\frac{dz}{z\psi(z)} .
\]
By Jensen and the tangent bound, each unstopped useful block drops the conditional mean of \(J(W_i)\) by at least \(c\); other blocks do not increase it. Stopping at \(T\) and telescoping therefore bounds the expected number of useful blocks strictly before \(T\), uniformly even for a quenched trajectory, by \(C J(1)\). Since
\[
 J(1)\le C_d N^{2/d}+C M_n^2\log N=O(n^2),
\]
(6) gives
\[
 P(T>k)\le C/(\mu k)+4\kappa/b_0+C_\kappa n^2/k.                          \tag{7}
\]
For any prescribed small failure target, choose \(\kappa\) small first and then take \(k=K(n^2+1/\mu)\) rounded to an integer, with \(K\) large. Then \(P(T>k)\) falls below that target.

## 4. Deterministic-time mixing, and arbitrary starts

At the deterministic time \(kh\), split the joint law into the successful subprobability \(\sigma\) from \(\{T\le k\}\) and its complement. For each fixed environmental trajectory and coins up to that time, condition successively on \(T=i\) and the set history at \(i\). The walk is then uniform on \(S_i\), so its density relative to \(u\) is at most \(1/\beta\). The subsequent doubly stochastic kernels preserve that pointwise bound, since the actual walk transitions are unchanged by the coupling. Summing over successful \(i\) and histories gives a subprobability density at most \(1/\beta\) conditional on the environmental trajectory. Because the environment marginal is stationary, this proves \(d\sigma/d\nu\le1/\beta\) for the joint state at time \(kh\).

The success event is measurable at that time in the actual adapted coupling; thus the future joint chain starts from \(\sigma\) on the successful subprobability. By (4), after a further \(C_\varepsilon(n^2+1/\mu)\) the distance of its evolution from \(\sigma(1)\nu\) in total variation is as small as desired, since \(\|d\sigma/d\nu-\sigma(1)\|_2\le\beta^{-1/2}\). The unsuccessful mass contributes at most \(P(T>k)\). This proves assertion 1, using the lower bound of PSS, Theorem 1.7, for the equivalence in the stated range of \(\varepsilon\).

For assertion 2 start from any deterministic joint state; let \(m_e=dN\) be the number of edges. First wait \(t_0=C_p\log N/\mu\). The absolute environment marginal has density at most 2 relative to \(\pi_p\): each bit has law \(p+(\eta_0(e)-p)e^{-\mu t_0}\) and the product likelihood is bounded by \(\exp(C_p m_e e^{-\mu t_0})\). The environment marginal retains this domination thereafter. At \(t_0\) the law of the environment seen from the walker has density at most \(2N\) relative to \(\pi_p\), by summing the contributions of all \(N\) possible positions and using invariance of \(\pi_p\) under translations. The \(L^2\) gap \(\mu\) of the seen process now brings this relative environment law within any fixed small total variation tolerance of \(\pi_p\) after another \(t_1=C_{p,\varepsilon}\log N/\mu\). Reset the evolving set to the singleton containing the current walker at \(t_0+t_1\). The success criterion \(T\le k\) in the fresh construction is translation invariant, so its probability depends on the state at reset only through the relative environment. Consequently (7) applies with an additive cost at most that total variation tolerance, with no assumption that the *absolute* position and environment are independent at reset. For the successful subprobability at its new deterministic endpoint, the same conditional argument is applied given the position at reset as well as future environment through the endpoint. The absolute environment marginal remains dominated by \(2\pi_p\), so \(d\sigma/d\nu\le 2/\beta\). Now conclude by the same joint-gap finish. The total clock is \(O(n^2+\log n/\mu)\).

The worst-state lower bound \(\Omega(n^2)\) follows from the prior stationary-environment walker lower bound by convexity over initial environments and projection onto the walker. For \(\Omega(\log n/\mu)\), start all edges closed. At \(t=(\log m_e)/(4\mu)\) the open-edge count has mean below equilibrium by \(p m_e^{3/4}\) and both variances are \(O(m_e)\); a count threshold midway separates the environment laws with probability \(1-o(1)\). Projection onto the environment proves the required lower bound at every fixed accuracy in \((0,1)\). The upper bound and both lower bounds together prove assertion 2.