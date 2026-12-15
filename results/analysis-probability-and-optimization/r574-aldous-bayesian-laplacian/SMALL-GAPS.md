# Small-gap statistics for the Poisson–gamma Laplacian on high-girth expanders

Research draft; companion to the fixed logarithmic-time profile in [PROOF.md](PROOF.md). The assertions here are separate from that limit. They use bounded-degree robustness under sparse weakening and elementary rare-event statistics, not the fixed-\(c\) variational formula.

## 1. Model and finite-size limits

Let \(G_n\) be deterministic connected simple \(d\)-regular graphs on \(n\to\infty\) vertices, \(d\ge3\) fixed, whose girth tends to infinity. Assume only \(\lambda_2(L_{G_n})\ge a>0\) for all sufficiently large \(n\), where \(L\) is the positive unnormalized counting-measure Laplacian; a near-Ramanujan bound is not needed. Each edge independently has count \(N_e\sim \mathrm{Pois}(t)\), and conditionally the weights are independent with \(W_e\sim\mathrm{Gamma}(N_e+1,\text{rate }t+\beta)\), where \(t=t_n>0\) and \(\beta\ge0\) is fixed. The normalized flat posterior is \(\beta=0\); the proper \(\mathrm{Exp}(1)\) prior gives \(\beta=1\). This is the one-time model from [Aldous's problem](https://www.stat.berkeley.edu/~aldous/Research/OP/gap_ion.html).

Write
\[
 \pi_x=\sum_{y\sim x}W_{xy},\quad
 s_n=\frac{e^t n^{-1/d}}{t+\beta},\quad
 \kappa_n=t e^t n^{-1/d},\qquad
 H_j(z)=\sum_{k=0}^{\infty}\frac{z^k}{k!(k+j)!}.
\]
Here \(0=\lambda_1<\lambda_2\le\cdots\) are the eigenvalues of \(L_W\).

**Theorem.** The following statements hold for the joint count-and-posterior law.

1. If \(\kappa_n\to\kappa\in[0,\infty)\), then for every \(x\ge0\),
   \[
    \mathbb P(\lambda_2/s_n>x)\ \longrightarrow\
       \exp[-x^d H_d(d\kappa x)].
   \tag{1}
   \]
   More generally the point process of the nonzero eigenvalues divided by \(s_n\) converges to the Poisson point process on \([0,\infty)\) whose intensity on \([0,x]\) is \(x^d H_d(d\kappa x)\). This includes the entire range \(t/\log n\to c<1/d\) (with \(c\ge0\)); there \(\kappa=0\) and the survival in (1) is \(\exp(-x^d/d!)\). The transition \(\kappa\in(0,\infty)\) is the shifted window \(t+\log t-(\log n)/d\to\log\kappa\).
2. Suppose \(\kappa_n\to\infty\) and \(\log\kappa_n=o(\sqrt t)\). Put
   \[
   C_d=(2d)^{-d}(2\pi)^{-1/2},
   \quad R_n+(d-\tfrac12)\log R_n=d\log\kappa_n-\log C_d,
   \qquad R_n>0.
   \tag{2}
   \]
   For every real \(x\),
   \[
    \mathbb P\left(2\sqrt{d\,t(t+\beta)\lambda_2}-R_n>x\right)
       \ \longrightarrow\ \exp(-e^x).
   \tag{3}
   \]
   The same transformation of all nonzero eigenvalues gives convergence to a Poisson point process on \(\mathbb R\) with intensity \(e^x\,dx\). In particular, when \(t=(\log n)/d+O(1)\), the leading gap is
   \[
     \frac{t^2}{(\log t)^2}\lambda_2\ \longrightarrow\ \frac d4
     \quad\text{in probability}.
   \tag{4}
   \]

These are annealed distributional limits. No almost-sure conditional posterior law or joint-time fluctuation theorem is asserted.

## 2. A deterministic robust core lemma

Fix an integer \(L\ge2\) large enough that \(d/(L+1)\le a/4\), and let \(D=2L\). Declare weights less than a threshold \(r>0\) weak. On the set of weak edges, make an auxiliary adjacency when the minimum graph distance between their endpoints in \(G=G_n\) is at most \(D\). Suppose every component for this adjacency contains at most \(d\) weak edges, and suppose \(\mathrm{girth}(G)>L\). Delete all weak edges to form the strong graph \(H\); let \(T\) be its isolated vertices, and \(C=V\setminus T\). The original distance between two distinct members of \(T\) is greater than \(D\): otherwise the union of their two stars, of size at least \(2d-1>d\), belongs to one weak component. In particular they have no adjacent pairs or common neighbors, and all their neighbors are in \(C\).

We claim \(H[C]\) has a uniform unweighted edge expansion \(h=\min(1,(d-2)/2,a/4)>0\), on sets of size at most \(|C|/2\). It suffices to prove the claim for nonempty sets \(S\subset C\) such that \(H[S]\) is connected: the boundaries in \(H\) of distinct induced components add without overlap. If \(|S|=1\), the vertex has a strong edge by definition. If \(2\le |S|\le L\), the original graph induced by \(S\) is a tree, so \(|\partial_G S|=(d-2)|S|+2\). Every weak boundary edge belongs to one auxiliary component, since its endpoint in \(S\) is at graph distance at most \(|S|-1\) from the endpoints in \(S\) of the other weak boundary edges. At most \(d\) of these edges can be weak, leaving at least \((d-2)(|S|-1)\) strong. If \(|S|>L\), choose one endpoint inside \(S\) from each weak component having an edge in \(\partial_G S\). The representatives are at pairwise graph distance greater than \(2L\), so their balls of radius \(L\) in \(H[S]\) are disjoint. Each ball contains at least \(L+1\) vertices because \(H[S]\) is connected and \(|S|>L\). The number of weak boundary edges is therefore at most \(d|S|/(L+1)\). The assumed spectral gap tested on the centered indicator of \(S\) gives \(|\partial_G S|\ge a|S|(1-|S|/n)\ge a|S|/2\). Hence \(|\partial_H S|\ge a|S|/4\), giving the claim. Strong boundary edges cannot join \(T\).

The weighted strong graph on \(C\), all of whose weights are at least \(r\), thus has Poincaré constant
\[
  \gamma=\frac{r h^2}{2d}.
\tag{5}
\]
For completeness, for nonnegative \(g\) supported on a set of size at most \(|C|/2\), the coarea inequality on levels of \(g^2\) gives \(\sum_{xy\in E(H[C])}|g(x)^2-g(y)^2|\ge h\|g\|_2^2\). By Cauchy–Schwarz and the degree bound, this implies unweighted energy at least \(h^2\|g\|_2^2/(2d)\). Subtract a median from an arbitrary real \(f\); apply this conclusion to its positive and negative parts separately, then use that the squared energy of their signed difference is at least the sum of their energies and that subtracting the mean minimizes the squared norm. This proves (5).

List the weighted degrees of all vertices in increasing order \(\pi_{(1)}\le\cdots\le\pi_{(n)}\). For \(j<n\) with \(\pi_{(j)}<r\), the first \(j\) vertices in the ordering belong to \(T\). The deterministic estimates are
\[
 \frac{\pi_{(j)}}{1+2\pi_{(j)}/\gamma}
        \ \le\ \lambda_{j+1}(L_W)\
        \le\ \frac{\pi_{(j)}}{1-j/n}.
\tag{6}
\]
The upper bound follows by taking the \(j\)-dimensional space of functions supported on these isolated-star centers and subtracting their global mean. There are no edges between them, so their energy is at most \(\pi_{(j)}\) times the initial squared norm, while the new squared norm is at least \(1-j/n\) times that norm.

For the lower bound, use the coordinates \(v_y=f(y)-\bar f_C\) on \(C\) and \(u_x=f(x)-\bar f_C\) on \(T\). These give a linear bijection from \(\mathbf1^\perp\) to \(\{v:\sum_{y\in C}v_y=0\}\oplus\mathbb R^T\), and \(\|f\|^2\le\|u\|^2+\|v\|^2\) for \(f\in\mathbf1^\perp\). Keep half the core bound (5), and use the other half in the square completion
\[
  W_{xy}(u_x-v_y)^2+(\gamma/2)v_y^2
       \ \ge\ \frac{W_{xy}}{1+2W_{xy}/\gamma} u_x^2 .
\]
A core vertex \(y\) is used by at most one such edge, exactly because \(T\) has no common neighbors. This leaves a lower energy bound \((\gamma/2)\|v\|^2+\sum_{x\in T}[\pi_x/(1+2\pi_x/\gamma)]u_x^2\), since \(W_{xy}\le\pi_x\). The diagonal coefficients on \(T\) are all less than \(\gamma/2\) and are increasing functions of \(\pi_x\). The min–max principle in the given linear coordinates, using the norm inequality, gives (6). This argument uses the actual weights on star edges, not the cutoff in place of the star conductance.

## 3. Choice of cutoff

For fixed \(D,d\) the number of possible connected weak-edge sets of size \(d+1\) is \(O(n)\), by counting connected sets in the bounded-degree auxiliary graph on all edges. Thus every weak component has at most \(d\) edges with probability tending to one whenever the one-edge weak probability is \(o(n^{-1/(d+1)})\). We choose the cutoff so that it also dominates the first finitely many weighted degrees.

Fix \(c_0\) with \(1/(d+1)<c_0<1/d\). On \(t>c_0\log n\) use a fixed \(r=u\in(0,1)\) sufficiently small that \((d+1)c_0(1-\sqrt u)^2>1\). Formula (6) in [PROOF.md](PROOF.md), or the one-edge exponential Markov bound at \(s=1-u^{-1/2}\), gives weak probability at most \(\exp[-t(J(u)+o(1))]\) as \(t\to\infty\), with \(J(u)=(1-\sqrt u)^2\). This is \(o(n^{-1/(d+1)})\). When \(\kappa_n\) is bounded, \(s_n=o(r)\) on this part of the sequence. When \(\kappa_n\to\infty\) as in part 2, \(t/\log n\to1/d\), so eventually this is the only cutoff used.

For \(t\le c_0\log n\), choose
\[
 r=s_n n^\zeta,\qquad
 0<\zeta<\min\{1/d-c_0,\ 1/d-1/(d+1)\}.
\]
Then \((t+\beta)r=e^tn^{-1/d+\zeta}\to0\) and \(t(t+\beta)r\to0\). The one-edge gamma-mixture bound (7) below gives
\(\mathbb P(W_e<r)\le e^{-t}(t+\beta)r H_1(t(t+\beta)r)=O(n^{-1/d+\zeta})\). This is again \(o(n^{-1/(d+1)})\), and \(s_n/r=n^{-\zeta}\to0\). This cutoff proof does not require \(t\to\infty\) in part 1, even for the flat prior.

## 4. Extreme weighted degrees

The sum of weights over \(j\) distinct edges, multiplied by \(t+\beta\), has a unit-rate gamma law with shape \(j+K\) conditionally on \(K\sim\mathrm{Pois}(jt)\). For \(z\ge0\), bounding the exponential in the gamma integral between \(e^{-z}\) and one gives
\[
 e^{-z}e^{-jt}z^j H_j(jtz)
 \ \le\
 \mathbb P\big((t+\beta)\textstyle\sum_{e=1}^j W_e\le z\big)
 \ \le\
 e^{-jt}z^j H_j(jtz).
\tag{7}
\]
This formula is exact as a two-sided bound for all \(t>0\).

For part 1, set \(z=(t+\beta)s_n x=e^tn^{-1/d}x\). Under bounded \(\kappa_n\), \(z\to0\) for fixed \(x\): for bounded \(t\) this follows from the expression \(e^t n^{-1/d}x\); for large \(t\) use \(z=\kappa_n x/t\). By (7) with \(j=d\),
\[
  n\,\mathbb P(\pi_x/s_n\le b)\ \longrightarrow\ b^d H_d(d\kappa b)
  \quad(b\ge0).
\tag{8}
\]
Here \(x\) in the probability is a vertex and \(b\) is the threshold. The one-edge probability at threshold \(s_n b\) is \(O(n^{-1/d})\), again by (7) and boundedness of \(H_1(\kappa_n b)\).

For part 2, write \(z_n(b)=(R_n+b)^2/(4d)\), so the raw weight threshold is \(z_n(b)/[t(t+\beta)]\) for every fixed \(b\) and large \(n\). From (2), \(R_n\sim d\log\kappa_n\), and \(z_n(b)=o(t)\). By (7),
\[
 n\,\mathbb P\big(2\sqrt{d\,t(t+\beta)\pi_x}-R_n\le b\big)
   =(1+o(1))\kappa_n^{-d}\,z_n(b)^d H_d(d z_n(b))
   \longrightarrow e^b.
\tag{9}
\]
To verify the last limit, \(H_d(z)=z^{-d/2}I_d(2\sqrt z)\) by the power series for the modified Bessel function, and \(I_d(R)\sim e^R/\sqrt{2\pi R}\) as \(R\to\infty\) for fixed \(d\). The latter follows directly by Laplace's method from \(\pi^{-1}\int_0^\pi e^{R\cos\theta}\cos(d\theta)\,d\theta\); this integral equals the series by extracting the \(d\)-th coefficient of \(\exp[(R/2)(e^{i\theta}+e^{-i\theta})]\). In detail, set \(u=\sqrt R\,\theta\), and use \(1-\cos\theta\ge 2\theta^2/\pi^2\) on the integration range to justify dominated convergence to \(\int_0^\infty e^{-u^2/2}du\). Putting \(R=2\sqrt{d z}\), \(z^d H_d(dz)=(R/(2d))^d I_d(R)\sim C_d R^{d-1/2}e^R\), which with (2) gives (9). The one-edge probability at the raw threshold of (9) is \(n^{-1/d+o(1)}\) or smaller: use (7) with \(j=1\), the bound \(H_1(z)\le e^{2\sqrt z}\) by the positive series of \(e^{\sqrt z}\), and \(t/\log n\to1/d\).

In either regime, weighted degree counts in disjoint transformed intervals converge jointly to independent Poisson variables with means determined by (8) or (9). We include the dependence argument. Take any finite list of disjoint intervals, all bounded above, and compute a mixed factorial moment of fixed total order \(m\). An \(m\)-tuple of distinct vertices with no pair adjacent has disjoint sets of incident edges, so the expectations of its interval indicators factor. There are \(n^m(1+O_m(1/n))\) such tuples. Otherwise group the marked vertices into connected components for their induced adjacency in \(G_n\), retaining the labeled interval of each vertex. With a constant depending on \(m,d\), the number of configurations with \(\ell\) components is \(O(n^\ell)\). Distinct components use disjoint edge sets. Each singleton has event probability \(O(1/n)\). Every component of size at least two contains an adjacent pair. Both upper-threshold events for the pair require **all \(2d-1\)** edges incident to the pair to lie below the largest raw cutoff in the list, so its probability is at most \(p^{2d-1}\) where \(p\le n^{-1/d+o(1)}\) is that one-edge probability. Since \(n p^{2d-1}\to0\), the contribution of every tuple type containing a nonsingleton component tends to zero. The mixed factorial moments therefore converge to those of the stated independent Poisson vector. First moments give tightness; ordinary moments all converge by the factorial expansions, and the limiting Poisson vector is moment-determinate, giving the claimed joint law.

In particular every fixed number of smallest transformed weighted degrees converges jointly to the corresponding first points, since all threshold count laws just established are continuous in the real endpoints, with the expected count tending to infinity as the upper endpoint grows. The first weighted-degree point tends neither to the unbounded lower end in (9) nor to an atom at zero in (8).

## 5. Transfer to eigenvalues and scope

In part 1, each fixed \(j\) has \(\pi_{(j)}=O_{\mathbb P}(s_n)\), while the cutoff satisfies \(s_n/r\to0\). On the event of the robust core, (6) consequently gives \((\lambda_{j+1}-\pi_{(j)})/s_n\to0\) in probability. In part 2, each fixed \(j\) has
\[
  2\sqrt{d\,t(t+\beta)\pi_{(j)}}=R_n+O_{\mathbb P}(1),
  \quad \pi_{(j)}=O_{\mathbb P}(R_n^2/t^2)=o_{\mathbb P}(1),
\]
and the cutoff is fixed. Formula (6) changes the square-root expression by at most \(O_{\mathbb P}(R_n^3/t^2+R_n j/n)=o_{\mathbb P}(1)\), using \(R_n=o(\sqrt t)\). Thus the first points in either theorem converge jointly to the same points as the ordered weighted degrees. For full point process convergence, truncate after the first \(m\) points on any fixed bounded-above interval. The probability that more than \(m\) points are needed is bounded by the chance the \((m+1)\)-st transformed eigenvalue lies below the upper endpoint, which has the limiting Poisson tail by the fixed-order result. Let \(m\to\infty\). The first point gives (1) and (3); for (4), note \(R_n\sim d\log t\) when \(t=(\log n)/d+O(1)\), and \(t/(t+\beta)\to1\).

For interpretation and prior work: the exact power \((t+\beta)^{-1}e^t n^{-1/d}\), the shifted window, and the Bessel/Gumbel transition come from the Poisson–gamma posterior, not from ordinary graph connectivity. [Flegel, *Localization of the principal Dirichlet eigenvector in the heavy-tailed random conductance model*](https://arxiv.org/abs/1608.02415), already proves equivalence to minimum local conductance in a fixed-disorder lattice model with Dirichlet boundary. Her follow-up [*Eigenvector localization in the heavy-tailed random conductance model*, main theorem, Corollary 2.3 and §5](https://arxiv.org/abs/1801.05684) proves the corresponding first-(k) order-statistic laws in that setting and uses the same adjacent-pair/connected-component rare-event bound. Those mechanisms are prior. Here the deterministic robust core is on a finite expander, the Laplacian has a constant zero mode, and the weights vary with \(n\); the claimed new scope is the Poisson–gamma scales and transition laws in this different model. The two finite-size regimes proved here do not specify fluctuation laws for all sequences above the shifted critical window.
