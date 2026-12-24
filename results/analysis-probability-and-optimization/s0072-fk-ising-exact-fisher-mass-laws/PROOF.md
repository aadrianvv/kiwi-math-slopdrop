# Exact Fisher asymptotics for the full-plane critical FK–Ising cluster

Use critical nearest-neighbor bond FK with \(q=2\) on \(\mathbb Z^2\), \(p_c=\sqrt2/(1+\sqrt2)\). Write \(C(0)\) for the cluster of the origin, \(V=|C(0)|\), \(F(n)=\mathbb P(V\ge n)\), \(a=1/8\), \(d=15/8\), and \(\zeta=a/d=1/15\). Let \(\Delta f(n)=f(n+1)-f(n)\). There is \(c_{\rm FK}\in(0,\infty)\) such that, for every fixed \(j\ge0\),
\[
 (-1)^j\Delta^j F(n)\sim c_{\rm FK}(\zeta)_j n^{-j-\zeta}.
 \tag{1}
\]
In particular \(\mathbb P(V=n)\sim(c_{\rm FK}/15)n^{-16/15}\) and the number of \(n\)-clusters per lattice site, \(\mathbb P(V=n)/n\), is asymptotic to \((c_{\rm FK}/15)n^{-31/15}\).

We also obtain the Palm spatial limit that gives the amplitude. Set
\[
             \mathcal M_R=R^{-d}\sum_{x\in C(0)}\delta_{x/R},\qquad R>0 .
\]
There is a \(\sigma\)-finite measure \(Q\) on the space of nonzero finite measures on \(\mathbb R^2\), with its weak topology, such that for every \(u>0\),
\[
 R^a\,\mathcal L(\mathcal M_R;\,V\ge u R^d)
      \ \Longrightarrow\  Q|_{\{\mu(\mathbb R^2)\ge u\}},\qquad
 Q(\mu(\mathbb R^2)\ge u)=c_{\rm FK}u^{-\zeta}.
 \tag{2}
\]
If \(D_\lambda\mu=\lambda^{-d}(x\mapsto x/\lambda)_*\mu\), then \((D_\lambda)_*Q=\lambda^{-a}Q\). Thus conditioning on \(V\ge n\) gives a genuine spatial probability law at scale \(n^{1/d}\). No spatial limit conditioned on the single value \(V=n\) is claimed here.

**Prior scope.** [Duminil-Copin–Manolescu, Theorem 1.9, equation (1.23), 2022](https://doi.org/10.1017/fmp.2022.16) prove the correct tail **up to constants**, \(\mathbb P(V\ge n)\asymp\pi_1(\varphi(n))\), where \(r^2\pi_1(r)\) is inverted by \(\varphi\). The wired and free one-arm comparison at \(q=2\) gives \(\pi_1(r)\asymp r^{-1/8}\), so their result already gives \(\asymp n^{-1/15}\), not a new exponent assertion here. The exact site-density exponent \(31/15\) is the standard Fisher scaling prediction, tested in [Hou–Fang–Wang–Hu–Deng (2019), cluster-number density](https://arxiv.org/abs/1811.03358). The same-model numerical scaling, the prior bounded-domain FK area limits, and the exact magnetic exponent are not equivalent to (1) or (2). The Fourier-to-local step follows the independent-percolation [R404 FISHER §§4–6](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/main/results/analysis-probability-and-optimization/r404-near-critical-cluster-profile/FISHER.md); the FK-specific wiring and single-reservoir phase gap are supplied by the [critical FK tagged-density theorem, §§2–3](camia-jiang-newman-fk-ising-joint-cluster-mass-densities.md). The tail amplitude here instead comes from averaging a root against finite-domain cluster measures and then removing the boundary at the one-arm rate.

## 1. Comparison with free boxes at the correct rare-event scale

Write \(B_L=[-L,L]^2\) and fix a continuous nonnegative \(\varphi\) supported in \(B_1\) with integral one. For each fixed \(L>2\), condition the infinite FK sample on the exterior edges of its lattice \(B_{LR}\); the inside law has the induced boundary partition \(\xi\). Couple this law to the free law in the same box, starting from the entire original boundary. Reveal in both copies all edges successively encountered in exploring the \(\xi\)-copy's boundary-connected set (all edges incident to a reached vertex, with neighbors added whenever the upper edge is open). For the next edge conditional opening laws are ordered, because the two revealed configurations are ordered and the two boundary partitions are ordered. Use a fresh shared uniform for the ordered pair. Adaptive edge choice is harmless even though determined by the joint history: for each copy and each full-configuration test the expectation under that copy's ordinary conditional law given its current record is a martingale for the joint reveal, since the next revealed marginal is exactly the prescribed one. At completion all contact edges from the reached set to the unreached set are closed in both copies; no edge with both endpoints unreached has been tested. The remaining graph in both copies has the same free law. Sample it identically. Thus every \(\xi\)-copy cluster not attached to the original boundary is identical to its free-copy counterpart, including its whole infinite-volume cluster when the first copy is the restriction of the infinite law. This is the usual spatial Markov coupling, with the entire reached set started from all original boundary vertices, irrespective of how those vertices are wired.

For each fixed lattice \(x\) with \(x/R\in B_1\), failure of this equality is bounded by the upper-copy probability of the physical arm from \(x\) to \(B_{LR}\)'s boundary. The wired one-arm upper bound is \(C((L-1)R)^{-a}\). This is an absolute error at the scale of the rare root, not an unscaled total variation estimate for a whole unit window. After translating each root to zero and spatially averaging it, any bounded Borel test \(G\) of the scaled measure therefore satisfies, for \(u>0\),
\[
 \left| R^a\mathbb E_\infty[G(\mathcal M_R)1_{\{V\ge uR^d\}}]
   -\frac{\mathbb E_{B_L,R}^{\rm free}\sum_C 1_{\{v_C\ge u\}}
             \int \varphi(x)G((\tau_{-x})_*\mu_C)\,d\mu_C(x)}
          {R^{-2}\sum_{y\in\mathbb Z^2}\varphi(y/R)}\right|
          \le C\|G\|_\infty(L-1)^{-a}.
 \tag{3}
\]
Here \(\tau_{-x}(y)=y-x\); the free-cluster measures in the box use the full cluster in that box with mass \(v_C=\mu_C(B_L)\). Equation (3) follows by multiplying each root comparison by \(R^{-2}\varphi(x/R)\), using translation invariance on the infinite side, and noting \(R^{a-2}=R^{-d}\). It holds uniformly in all \(u\) and all sufficiently large \(R\). It does not assert that a full infinite ensemble can be restricted as free.

## 2. Passing to the Palm law

At fixed \(L\) the free-cluster measure ensemble converges by [Camia–Jiang–Newman, Appendix Theorem B](https://arxiv.org/pdf/1707.02668#page=23), citing Camia–Conijn–Kiss. The companion's no-positive-mass-atom and matching result applies to this square by deterministic rescaling from the unit square. For bounded continuous \(G\) on the space of finite measures the numerator in (3) converges in law to the corresponding continuum random sum. Indeed the mass threshold is almost surely not attained, only finitely many limiting clusters above a smaller positive cutoff occur, and translations and integration against \(\mu_C\) are continuous on a fixed compact spatial support. The sum is bounded by \(\|G\|_\infty\|\varphi\|_\infty u^{-1}\sum_C v_C^2\), which is uniformly integrable. Specifically the Edwards–Sokal signed total magnetization \(M_R\) in the free square has \(\mathbb E[M_R^2\mid{\rm FK}]=\sum_C v_C^2\). Conditional Jensen and the uniform fourth moment of \(M_R\), from [Camia–Garban–Newman II, Proposition 2.1(ii)](https://arxiv.org/pdf/1307.3926#page=4) and rescaling a square of fixed side \(2L\), give the required \(L^2\) bound. This proves expectation convergence, to a finite measure \(Q^L_u\).

By (3), for any fixed \(L,L'\) and bounded continuous \(\|G\|_\infty\le1\), the integrals against \(Q^L_u,Q^{L'}_u\) differ by at most \(C((L-1)^{-a}+(L'-1)^{-a})\). The space of finite measures on \(\mathbb R^2\) is Polish in its weak topology, and for finite regular Borel measures testing bounded continuous functions gives the total variation norm. Thus \(Q_u^L\) is Cauchy in total variation as \(L\to\infty\), defining a finite \(Q_u\); (3) gives the claimed weak rooted limit. For \(u'<u\), restriction of \(Q^L_{u'}\) to masses \(\ge u\) gives exactly \(Q^L_u\); total variation passage proves consistency for all positive cuts. Exhausting by cuts tending to zero constructs \(Q\) and identifies \(Q_u\) as its restriction. Each \(Q^L_{u'}\) assigns zero mass to any fixed positive mass level by the companion; total variation yields this also for \(Q\). The identity \(\mathcal M_{\lambda R}=D_\lambda\mathcal M_R\) gives the stated covariance by (2) on every positive cut, including its exact coefficient. Equivalently changing \(R\) to \(u^{1/d}R\) gives
\[
       \lim_{R\to\infty}R^a\mathbb P(V\ge uR^d)
        =u^{-a/d}\lim_{R\to\infty}R^a\mathbb P(V\ge R^d).
\]
The rightmost limit \(c_{\rm FK}=Q_1(\text{whole space})\) is positive and finite by the earlier comparison \(\mathbb P(V\ge n)\asymp n^{-1/15}\). Taking real \(R=n^{1/d}\) proves (1) for \(j=0\). The value is not claimed to be an elementary constant.

## 3. From shells to a pointwise lattice theorem

Let \(\rho=\max_{x\in C(0)}|x|_\infty\), almost surely finite by the one-arm bound. For dyadic \(r\ge1\) put \(S_r=\{r\le\rho<2r\}\), \(M=r^d\), and \(p_r(n)=\mathbb P(S_r,V=n)\). The reservoir proof in the companion §3 applies in \(B_r\) and can expose the whole complement of the chosen wired-circuit interiors out to layer \(2r\). The two tested layers and root are outside the hidden interiors, so membership in \(S_r\) is measurable by rerouting on open boundary circuits. On the shell the full volume is a visible count plus the independent wired masses of its attached circuits. Using the phase gap and (6) of that proof gives
\[
       |\mathbb E[1_{S_r} e^{i\theta V}]|
               \le C r^{-a}\exp(-c r|\theta|^{1/d}),\qquad |\theta|\le\pi .
\]
For bounded \(r\) or when the phase scale does not fit, the one-arm bound suffices as before. Lattice Fourier inversion, also after fixed differences, yields
\[
           \sup_n|\Delta^j p_r(n)|\le C_j r^{-a} M^{-1-j}. \tag{4}
\]

We give the rooted moment bound needed to sum over all shells. On \(S_r\) every cluster vertex, including the origin, has an arm of length at least \(r/2\) in its own coordinates; at least one of the origin and a vertex on layer \(r\) is that far away. Count \(m\) potential cluster vertices in \(B_{2r}\) together with the origin. For distinct points take disjoint one-arm neighborhoods with radii a fixed fraction of the smaller of \(r\) and their nearest-neighbor distances. Repeated points reduce to lower-order moments (and the origin is always counted once). The arbitrary-boundary one-arm upper bounds multiply by successive conditional domination. After scaling by \(r\), their product is \(C_m r^{-a(m+1)}\) times a sum of the directed nearest-neighbor kernel products used in companion §4. Integrate the \(m\) free vertices with normalized lattice area; there is one fixed vertex at zero. Leaf summation works unless a leaf is the fixed vertex, in which case leave that path to its terminal component. If its component contains a cycle, remove a nonfixed cycle vertex, different from the one where the fixed root's path enters if the root is off-cycle, using Cauchy–Schwarz and the uniform row \(L^2\) bound, and then sum the remaining tree from its leaves toward the fixed root. If the root is on the cycle choose any other cycle vertex; cycles all have length at least two. The other components are integrated as usual. This gives
\[
   \mathbb E[1_{S_r} V^m]\le C_m r^{dm-a},\qquad
   \sum_{\ell\ge n}p_r(\ell)\le C_m r^{-a}\min(1,(M/n)^m). \tag{5}
\]

For use in the dyadic sum, (4)–(5) give
\[
 \sup_{\ell\ge n}|\Delta^j p_r(\ell)|
       \le C_{j,H}r^{-a}M^{-1-j}\min(1,(M/n)^H),\qquad H>0. \tag{6}
\]
Here are the interpolation details. A value \(z=p_r(\ell)\) and the first difference bound \(G_1=C r^{-a}M^{-2}\) ensure at least \(z/(2G_1)\) consecutive terms from \(\ell\) onward with height \(\ge z/2\) (the initial term covers the small ratio). Taking the square root of \(4G_1\) times the tail in (5) gives (6) for \(j=0\). For the higher orders let \(D_i=\sup_{\ell\ge n}|\Delta^i p_r(\ell)|\). The elementary estimate \(D_j\le C_j D_0^{1/(j+1)}D_{j+1}^{j/(j+1)}\) follows by taking the order-\(j\) forward difference with step \(h\) in the discrete Taylor expansion: \(\Delta_h^j p_r(\ell)=h^j\Delta^j p_r(\ell)+O_j(h^{j+1}D_{j+1})\). Optimize \(h\ge1\) or use \(D_j\le2^jD_0\) when the optimal step is smaller. Hence (4) at order \(j+1\) and the order-zero tail gain to arbitrary powers yield (6).

Sum (6) over dyadic \(r\), splitting at \(M=n\) and taking \(H>1+j+\zeta\). The case \(\rho=0\) has volume one and is irrelevant for large \(n\). Both geometric sums give
\[
               |\Delta^j\mathbb P(V=n)|\le C_j n^{-1-j-\zeta}. \tag{7}
\]
For a fixed \(j\ge1\), use \(h=\lfloor\epsilon n\rfloor\) and \(\Delta_h^j F(n)/h^j\), which averages \(\Delta^j F(n+i_1+\cdots+i_j)\) over \(0\le i_l<h\). Since \(\Delta F(n)=-\mathbb P(V=n)\), (7) bounds the difference from \(\Delta^j F(n)\) by \(C_j h n^{-1-j-\zeta}\). The already proved tail equivalent gives, after multiplication by \(n^{j+\zeta}\), the limit \(c_{\rm FK}\epsilon^{-j}\sum_{\ell=0}^j(-1)^{j-\ell}{j\choose\ell}(1+\ell\epsilon)^{-\zeta}\) for the averaged expression, within \(O_j(\epsilon)\) of the target. Send \(\epsilon\downarrow0\) to obtain the derivative \(c_{\rm FK}(-1)^j(\zeta)_j\). This proves (1). The number per site follows by weighting each \(n\)-cluster by one at each of its \(n\) vertices and dividing by \(n\) (or by the translation-invariant mass-transport identity).
