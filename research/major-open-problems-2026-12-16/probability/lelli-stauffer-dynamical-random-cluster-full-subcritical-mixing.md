# Optimal mixing for walks on subcritical dynamical random clusters

Research manuscript, 19 December 2026. Independent review requested.

[Lelli and Stauffer, *Mixing time of random walk on dynamical random cluster* (PTRF 189, 2024), §1.1 after Corollary 1.4](https://link.springer.com/article/10.1007/s00440-024-01262-8) expect their upper bound for the joint walk/environment process to extend from small \(p\) to the whole subcritical phase. Lelli asked the same full-subcritical question in his [2021 thesis, §6.3, printed p. 84](https://purehost.bath.ac.uk/ws/portalfiles/portal/217640984/thesis_Andrea_Lelli.pdf#page=97). It does so, for every \(q\ge1\). Their predicted \(n^2/\mu\) is the order for \(0<\mu\le1\); the sharp order for unrestricted \(\mu>0\) is \(n^2/(1\wedge\mu)\) with their fixed rate-one walker. Also, [Galanis, Goldberg and Mifsud (2026), PDF p. 3 after Theorem 1](https://arxiv.org/pdf/2605.06511#page=3) ask about slowing the environment on random regular graphs. The same argument gives the optimal order for every refresh rate, in their full tree-uniqueness parameter range. These are one comparison package. The \(q=1\) lattice case and general independent-percolation comparisons of [Hermon and Sousi](https://arxiv.org/abs/1902.02770), as well as Galanis–Goldberg–Mifsud's \(\mu\gtrsim\log N\) result, are prior.

## 1. Model and results

On a finite simple connected \(k\)-regular graph \(G\) with \(N\) vertices, the edges have an autonomous continuous-time heat-bath dynamics for the random-cluster law \(\nu=\nu_{G,p,q}\). Each edge clock has rate \(\mu\). The walker attempts moves at rate 1, chooses a neighbor uniformly, and moves if the edge is open. The joint reversible law is \(\pi\times\nu\), where \(\pi\) is uniform on the vertices. Mixing time is worst deterministic-start total variation at level \(1/4\). Relaxation time is inverse generator gap.

* For \(G=(\mathbb Z/n\mathbb Z)^d\), fixed \(d\ge1,\ q\ge1,\ 0<p<p_c(q,d)\), both joint times are
  \[
       t_{\rm mix}\asymp t_{\rm rel}\asymp\frac{n^2}{1\wedge\mu}.
  \tag{1}
  \]
* For a uniform simple \(k\)-regular graph on \(N\) vertices, fixed \(k\ge3,\ q\ge1,\ 0<p<p_{\rm u}(q,k)\) in the Galanis–Goldberg–Mifsud notation, with probability tending to one
  \[
       t_{\rm mix}\asymp \frac{\log N}{1\wedge\mu}
       \qquad\text{simultaneously for all }\mu>0 .
  \tag{2}
  \]

Constants depend on the displayed fixed parameters, not on \(n,N,\mu\). The \(q<1\) region, criticality and parameter sequences approaching criticality are not claimed. Equation (1) is for \(n\ge3\), so we do not need a convention for the two-vertex torus.

## 2. Open one edge, and repair the marginal before smoothing

The comparison here in fact works for any full-support edge law whose single-edge open conditional probabilities are uniformly at least \(a>0\). Let \(F\) be a function on the joint state space. Write \(\mathcal E_{\rm o}\) for the actual walker energy, \(\mathcal E_{\rm s}\) for the energy of unconstrained rate-one simple walk (each averaged over \(\nu\)), and \(\mathcal E_{\rm b}\) for the single-edge heat-bath energy with each clock rate 1, averaged over \(\pi\). For \(e=\{x,y\}\), condition on all other edges and let \(\theta=\nu(e\text{ open}\mid\eta_{-e})\). Denote the two differences \(F(x,\eta)-F(y,\eta)\) at \(e=1,0\) by \(A,B\), and the same-site flip differences by \(D_x,D_y\). Then \(B^2\le3(A^2+D_x^2+D_y^2)\), so
\[
   \theta A^2+(1-\theta) B^2
       \le \frac3a\{\theta A^2+\theta(1-\theta)(D_x^2+D_y^2)\}.
\]
The walker weight of each undirected edge is \(1/(Nk)\); the heat-bath contribution from an edge and a site has prefactor \(1/N\) and conditional variance \(\theta(1-\theta)D_x^2\). Thus \(\mathcal E_{\rm s}\le(3/a)(\mathcal E_{\rm o}+\mathcal E_{\rm b})\). Writing \(s=1\wedge\mu\), the actual joint form satisfies
\[
   \mathcal E=\mathcal E_{\rm o}+\mu\mathcal E_{\rm b}
          \ \ge\ c(a)\,[s\mathcal E_{\rm s}+\mu\mathcal E_{\rm b}].
   \tag{3}
\]
Indeed use half the actual form for the heat-bath term and the other half to dominate \(s(\mathcal E_{\rm o}+\mathcal E_{\rm b})\). For FK, the open conditional probability is either \(p\) or \(\widehat p=p/(p+q(1-p))\), regardless of the graph. Conditional independence between edges was not used. Tensorization of variance and Jensen give
\[
   \lambda_{\rm joint}\ge c(a)\min\{s\lambda_{\rm s},\,\mu\lambda_{\rm b}\},
   \tag{4}
\]
where the gaps on the right are those of rate-one simple walk and rate-one-per-edge heat bath. Explicitly, split \(\operatorname{Var}_{\pi\times\nu}F\) into \(\mathbb E_\pi\operatorname{Var}_\nu F(x,\cdot)\) and \(\operatorname{Var}_\pi\mathbb E_\nu F(x,\cdot)\). The latter spatial mean has base energy at most \(\mathcal E_{\rm s}(F)\).

Here is a useful warm start that involves no uniform pointwise estimate on the edge law. Let the actual system run up to an environment burn-in time, at which its marginal \(\nu'\) is within \(\epsilon=1/16\) of \(\nu\) in TV. Replace the marginal by \(\nu\), keeping the actual conditional distribution of the walker given each environment (arbitrary if \(\nu'\) vanishes there). This changes the joint law by exactly \(\|\nu'-\nu\|_{\rm TV}\). Propagating the two laws preserves this upper bound. The replacement law has density \(f\) relative to \(\pi\times\nu\) bounded above by \(N\), so \(\|f\|_2^2\le N\). Following this replacement, density evolves by the reversible joint semigroup, and \(V(t)=\|f_t\|_2^2\) obeys \(V'=-2\mathcal E(f_t)\). This is only an approximation of the burn-in distribution in TV; it is not an independence assertion.

## 3. Lattice torus

In \(d\ge2\), [Gheissari–Sinclair, Corollary 1.1(i) and the continuous-time Theorem 1.1](https://arxiv.org/pdf/2207.11195#page=3) give \(O(\log n)\) worst TV mixing for the standalone FK chain with rate-one edge clocks, at every fixed subcritical \(p,q\). The continuous-time statement and normalization are in their §2.4.1 and §3, PDF pp. 8–9. In particular \(\lambda_{\rm b}\ge c/\log n\): for a mean-zero eigenfunction scaled to supremum norm 1, choosing an extreme start gives \(2d_{\rm b}(t)\ge e^{-t\lambda_{\rm b}}\), where \(d_{\rm b}\) is the worst TV distance. Burn in \(O(\log n/\mu)\); changing the target accuracy by a fixed constant costs only a constant factor.

For \(d=1\) the same two environmental inputs follow directly. Couple all initial states and the upper independent Bernoulli-\(p\) refresh chain started fully open using the same edge clocks and uniform marks, at rate one. Upper domination is pointwise. At each deterministic time \(t\ge1\) the upper chain has all edges other than a prescribed \(e\) open with probability at most \(r^{n-1}\), \(r=p+(1-p)e^{-1}<1\). By the rate-one Poisson compensation formula, the chance of any ringing edge seeing all other upper edges open in \([1,T]\) is at most \(n(T-1)r^{n-1}\). At all other rings the two endpoints of the ringing edge in the cycle are disconnected once that edge is removed, so every coupled FK chain updates by the same Bernoulli-\(\widehat p\) value. All edges ring in \([1,T]\) except with probability at most \(ne^{-(T-1)}\). Thus \(T=1+C\log n\) gives the needed uniform burn-in, and again the displayed eigenfunction argument gives the gap bound.

To avoid losing a logarithm in smoothing on the torus, use the spatial average \(g(x)=\mathbb E_\nu f(x,\eta)\). It is nonnegative, \(\|g\|_{1,\pi}=1\), and the conditional-variance splitting gives \(V=\|g\|_{2,\pi}^2+\mathbb E_\pi\operatorname{Var}_\nu f(x,\eta)\). For \(U=\|g\|_2^2\) larger than a fixed constant the elementary torus Fourier bound is
\[
       \mathcal E_{\rm SRW}(g)\ge c_d n^{-2}U^{1+2/d}.
\]
Indeed each normalized Fourier coefficient is at most 1, and the number with frequency norm at most \(c_d' U^{1/d}\) is at most \(U/2\) for small enough \(c_d'\) (enlarge the fixed threshold). Also \(U\le N\), so the cutoff is at most \(n/4\). The continuous simple-walk eigenvalues above the cutoff are at least \(c_d n^{-2}U^{2/d}\), by the cosine formula. If the environmental variance contributes at least \(V/2\), (3) bounds \(\mathcal E(f)\) below by \(c\mu\lambda_{\rm b}V\). Otherwise the Fourier estimate and Jensen give at least \(c s n^{-2}V^{1+2/d}\). For \(V\) above a fixed threshold,
\[
   -V'\ge c V\min\{\mu\lambda_{\rm b},\,s n^{-2}V^{2/d}\}.
\]
The time for \(V\) to fall below that threshold is at most
\[
   C\left[\frac{\log N}{\mu\lambda_{\rm b}}+\frac{n^2}{s}\right]
     \le C'\frac{n^2}{s}.
\]
Here the reciprocal of the minimum is bounded by the sum of reciprocals, and the second integral is finite at infinity. Now (4) and \(\lambda_{\rm s}\asymp n^{-2}\) give another \(O(n^2/s)\) to reach TV \(1/16\). Together with the marginal repair, this proves the required mixing upper, and (4) already bounds relaxation above.

For the matching lower, [Lelli–Stauffer, Corollary 1.4](https://link.springer.com/article/10.1007/s00440-024-01262-8) gives \(t_{\rm rel}\ge c n^2/\mu\) throughout the stated subcritical phase. Separately, the spatial function \(\cos(2\pi x_1/n)\), independent of \(\eta\), has zero heat-bath energy and its actual walker energy is at most its unconstrained simple-walk energy, so gives \(t_{\rm rel}\ge c n^2\) for every \(\mu\). The eigenfunction inequality for the joint chain gives \(t_{\rm mix}\ge (\log2)t_{\rm rel}\). This also explains why the unrevised all-\(\mu\) wording of the original upper cannot apply at arbitrarily fast refresh with a rate-one walker.

## 4. Random regular graphs, including slow refresh

Use [Blanca and Gheissari, Theorem 1 and especially the proof in §6.3, equations (6.3)–(6.8)](https://link.springer.com/article/10.1007/s00220-021-04093-z). We detail the polynomial-error consequence needed for a constant continuous-time gap, since an \(O(\log N)\) TV bound alone would not give it. In their notation \(R=(1/2-\delta)\log_{k-1}N\). On the good graph set \(\Gamma_T\) of probability \(1-o(1)\), at \(T=C N\log N\) random single-edge updates, the sparsity-failure probability is at most \(N^{-2}\). After another \(C' N\log N\) updates, their two local equilibration errors are \(o(N^{-2})\) uniformly, and the boundary comparison error is \(O(\widehat p^{2R})\) per edge neighborhood. Their (6.3) makes \(N\widehat p^{2R}\le C N^{-\zeta}\) for a fixed \(\zeta>0\). Consequently the extremal monotone coupling has global failure chance \(O(N^{-\zeta'})\) for some \(\zeta'>0\), by their union bound (6.4). This bounds the worst TV distance from stationarity at that time. In the case \(q=1\) the same estimate is immediate by the independent update coupons.

Let \(P\) be the random single-edge transition matrix and \(m=O(N\log N)\) the last time. For a mean-zero eigenfunction with top nontrivial eigenvalue \(\lambda_2(P)\), normalize the sup norm to 1 and start where it is attained. Then \(\lambda_2(P)^m\le 2d_{\rm b}^{\rm disc}(m)\). The matrix \(P\) is positive semidefinite because it is an average of conditional-expectation projections. The displayed polynomial error forces \(1-\lambda_2(P)\ge c/N\), including \(\lambda_2=0\). The rate-one-per-edge generator is \(|E|(P-I)\), hence \(\lambda_{\rm b}\ge c\). Theorem 1 also gives the needed \(O(\log N/\mu)\) burn-in, either by Poissonizing the monotone coupling or by the usual continuous time conversion. [Friedman's random-regular spectral theorem](https://arxiv.org/abs/cs/0405020) gives \(\lambda_{\rm s}\ge c_k>0\) with probability tending to one. With these two events intersected, (4) gives the joint gap at least \(c s\). Starting from the repaired density, with variance at most \(N\), ordinary \(L^2\) contraction now finishes in \(O(\log N/s)\).

The standalone environmental marginal already needs \(\Omega(\log N/\mu)\) by the matching lower bound of Blanca–Gheissari, §7. This lower passes from discrete to continuous time: their proof uses the censored coupon count on \(N^\varepsilon\) disjoint test edges, and Poisson ring counts at fixed time concentrate. Equivalently their monotone extremal initials and increasing test provide the same lower by Poissonization. Independently, the joint dynamics needs \(\Omega(\log N)\) at every \(\mu\): a fixed-start walker makes at most its rate-one Poisson attempt count many jumps; with high probability by time \(c_k\log N\) it stays inside the graph ball of radius \(2c_k\log N\), which has \(o(N)\) vertices by deterministic bounded degree. Uniform stationarity assigns that ball \(o(1)\). These prove the lower in (2), and all good graph events and constants are independent of \(\mu\).

The two reductions needed to transfer a standalone environment theorem are the short edge comparison (3) and the marginal repair. Neither requires that the walk conditionally see FK equilibrium along its path, nor an approximation by independent configurations. The proofs use the cited static spatial-mixing results only to establish environment mixing (and, via the polynomial failure bound, the standalone gap on random regular graphs).
