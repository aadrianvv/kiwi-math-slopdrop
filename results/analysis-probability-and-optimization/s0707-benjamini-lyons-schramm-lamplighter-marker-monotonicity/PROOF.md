# A single positive-speed threshold for percolated lamplighter walks

**Research draft, 19 December 2026.** This is a companion to [positive lamplighter speed strictly below the base percolation threshold](benjamini-lyons-schramm-lamplighter-speed-below-base-threshold.md). It concerns the original switch-or-coordinate-move graph \(\Gamma=\mathbb Z_2\wr\mathbb Z^d\), \(d\ge3\), and Bernoulli **bond** percolation. [Benjamini–Lyons–Schramm (1999), Conjecture 1.4](https://rdlyons.pages.iu.edu/pdf/perturb.pdf#page=3) and [Chen–Peres (2003), p. 41](https://dmtcs.episciences.org/articles/3340/download#page=3) ask for positive speed on all supercritical clusters. Chen–Peres [Theorem 3.2 and Lemma 3.5](https://arxiv.org/pdf/math/0303321#page=13) use a finite wired marker fiber and a static Rayleigh comparison to the ordinary horizontal layers at the **same** parameter. The present comparison is instead **between percolation parameters**; an exact thinning inequality gives monotonicity of the **normalized annealed marker escape probability**, not of the numerical speed.

Let \(\alpha_d(p)\) be the probability, averaged over unconditional iid bond configurations at parameter \(p\) and over the **delayed** walk from the identity, of no positive-time return of the marker to its starting base site. At each integer time the delayed walk tries each of the \(2d+1\) generators with probability \(1/(2d+2)\), and otherwise holds, also holding on closed edges. Finite starting clusters contribute zero to \(\alpha_d(p)\).

**Theorem.** For \(0<p\le q\le1\),
\[
 \frac{\alpha_d(p)}{p}\le\frac{\alpha_d(q)}{q}.
 \tag{1}
\]
The function \(\alpha_d\) is right-continuous. For every \(p>p_c(\Gamma)\), the almost surely unique infinite cluster has positive ordinary simple-random-walk speed if and only if \(\alpha_d(p)>0\). Equivalently, if \(\alpha_d(p)>0\) the marker visits each fixed base site only finitely often almost surely; if \(\alpha_d(p)=0\), every base site that is ever visited is visited infinitely often almost surely. All assertions on the infinite cluster hold for almost every environment and all starting vertices of that cluster.

Consequently the parameters with positive speed form a single upper interval, with endpoint \(p_{\rm spd}\) satisfying
\[
 p_c(\Gamma)\le p_{\rm spd}\le
 \inf\{p\in(0,1):q_d(p)>p_c^{\rm bond}(\mathbb Z^d)\}
 <p_c^{\rm bond}(\mathbb Z^d),
 \tag{2}
\]
where \(q_d\) is the explicit virtual-bond density from the companion. Neither equality at \(p_c(\Gamma)\), nor inclusion of the endpoint if it is greater than \(p_c(\Gamma)\), is asserted. Formula (1) does not say the speed itself is monotone and is not conditioned on the root belonging to the infinite cluster.

## 1. A fixed-space variational formula and thinning

Couple the percolations using independent \(U_e\) uniform on \([0,1]\), one per edge of the Cayley graph, opening \(e\) at level \(p\) when \(U_e\le p\). Keep **all** marked environments \(U\), not their \(p\)-dependent infinite-cluster restriction. On the common space of \((U,z)\) with absolute base coordinate \(z\in\mathbb Z^d\), put \(\nu=\mathbb P_U\otimes\) counting measure. The group acts by \(T_g(U,z)=(g^{-1}U,z+\pi(g))\), where \(\pi\) is base projection. The delayed kernel \(P_p\) jumps by \(T_s\) when it attempts an open generator \(s\). The action preserves \(\nu\), and undirected bonds give reversibility. Its Dirichlet form is
\[
 \mathcal E_p(f)=\frac{1}{2(2d+2)}
  \sum_s\int {\bf1}_{\{U_{\{1,s\}}\le p\}}
                 |f(T_s(U,z))-f(U,z)|^2\,d\nu(U,z).
 \tag{3}
\]

Set \(A=\{z=0\}\), which has mass 1, and \(D_R=\{\|z\|_\infty\le R\}\) for integer \(R\ge1\). Let \(\alpha_{d,R}(p)\) be the annealed probability from \(\nu|_A\) of exiting \(D_R\) strictly before the first positive-time return to \(A\). Then
\[
 \alpha_{d,R}(p)=\min\{\mathcal E_p(f):f|_A=1,\ f|_{D_R^c}=0\}.
 \tag{4}
\]
Indeed the hitting function \(f_{p,R}\) with boundary values 1 on \(A\), 0 outside \(D_R\), harmonic inside the remaining states, is a minimizer by polarization; on components reaching neither boundary choose the hitting probability 0. It is in \(L^2(\nu)\), since \(D_R\) has finite \(\nu\)-mass. Its Dirichlet inner product is the integral over \(A\) of \(1-P_p f_{p,R}\). From \(A\), either exit or return occurs almost surely: if the path remains inside the base box it can change only those finitely many lamps, and in its resulting finite physical state space every state reached before exit has a path back to its starting vertex. Thus \(1-P_p f_{p,R}\) on \(A\) is precisely the exit-before-return probability, giving (4).

The voltage \(f_{q,R}\) depends on \(U\) only through the \(q\)-open configuration, even after re-rooting by a generator. Conditional on all \(q\)-bits, the \(p\)-open probability of each edge is \((p/q)\) times its \(q\)-open indicator. Consequently from (3)–(4),
\[
 \alpha_{d,R}(p)\le\mathcal E_p(f_{q,R})
       =\frac pq\,\mathcal E_q(f_{q,R})
       =\frac pq\,\alpha_{d,R}(q).
\]
As \(R\to\infty\), the exit-before-return events decrease to the no-return event up to probability zero. Indeed, a path which stays forever in any bounded base box cannot avoid return, by the finite-state argument above. This proves (1).

Until first exit or first return, a walk starting from the identity can see only the finitely many lamp configurations supported in the base box together with its one-step exit endpoints. Thus \(\alpha_{d,R}(p)\) is a polynomial in \(p\) by averaging the fixed-configuration hitting probabilities. The decreasing infimum \(\alpha_d(p)\) is upper semicontinuous; since it is nondecreasing by (1), it is right-continuous.

## 2. Marker dichotomy and relation to positive speed

The iid full environment viewed from the delayed walk is stationary, by (3) without the base-coordinate factor. The relative marker increments are then stationary as well. If \(\alpha_d(p)=0\), for each deterministic time \(j\) the probability that the marker never again revisits its location at \(j\) is zero. A countable union shows that every site visited at all is revisited infinitely often. In particular speed is zero: write the range size \(R_n\) as the sum of last-visit indicators in the interval \([0,n]\). By stationarity,
\[
 \mathbb E R_n=\sum_{k=0}^n
     \mathbb P(Z_1,\ldots,Z_k\ne Z_0)=o(n),
\]
where \(Z\) denotes the marker. The ambient lamplighter distance is at most \(3R_n\): traverse a spanning tree of the visited base set, ending at the present marker, and toggle each currently lit lamp once. The BLS speed existence theorem and boundedness of distance divided by time make the delayed speed zero almost surely. The same holds for ordinary simple random walk, since on an infinite cluster a move occurs with conditional probability at least \(1/(2d+2)\) each step, so the move clock grows at least linearly almost surely.

If \(\alpha_d(p)>0\), choose \(\epsilon>0\) such that the states \(B\subseteq A\) with quenched probability at least \(\epsilon\) of never returning to \(A\) have positive \(\nu\)-mass. They necessarily lie in the original infinite component; it is unique by amenability. Every visit to \(B\) has probability at least \(\epsilon\) to be the last, by the strong Markov property. Starting anywhere in \(B\), the expected total number of visits to \(B\) is therefore at most \(1/\epsilon\). Now apply the saturated-set/finite-mass first-return argument in [§3 of the companion](benjamini-lyons-schramm-lamplighter-speed-below-base-threshold.md). It requires exactly this finite integrated \(B\)-Green bound, uniqueness, and ergodicity of the Bernoulli lamp-subgroup action, all of which hold for the common iid uniforms just as for Bernoulli bits. It proves full marker transience. The final lamps are then coordinatewise well-defined, and [§4 of the companion](benjamini-lyons-schramm-lamplighter-speed-below-base-threshold.md) shows that the quenched boundary is nontrivial and the ambient speed strictly positive. Alternatively the final Chen–Peres speed argument after their Lemma 3.5 needs just \(\alpha_d(p)>0\). The holding-clock conversion in both directions concerns positivity only.

The inequalities (2) now follow from (1), from the impossibility of \(\alpha_d(p)>0\) without percolation, and from the strictly sub-base interval in the companion. The remaining part of the old question is whether \(\alpha_d(p)>0\) at **every** \(p>p_c(\Gamma)\).

## Independent overlapping work and exact novelty

Siyuan Li, [*Speed on Bernoulli percolation clusters of linear and virtually nilpotent-by-abelian groups*](https://hexagonmath.org/pdf/2612.04648v1), December 20, 2026, proves the full positive-speed result for linear groups, including the lamplighter group. Our exact draft versions were committed on December 19 at 15:57:58 UTC (ff5781dceccc8880356f1d7ab0b3132386072e96); this does not establish first public accessibility. We retain the independent proof and focus on distinct normalized annealed marker escape monotonicity/right continuity, the marker dichotomy and explicit detour/projection arguments, not a claim to the current frontier speed threshold.
