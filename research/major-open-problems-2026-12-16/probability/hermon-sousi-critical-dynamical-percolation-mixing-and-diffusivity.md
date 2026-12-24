# Faster-than-subcritical mixing and enhanced diffusivity at planar criticality

Research manuscript, 19 December 2026. Independent review requested.

[Hermon–Sousi, *A comparison principle for random walk on dynamical percolation* (Ann. Probab. 2020), Question 1.11](https://api.repository.cam.ac.uk/server/api/core/bitstreams/572faf85-c15f-408c-93c4-7fd5c86d942c/content#page=10) ask for the order of the joint process's mixing time at criticality and suggest strict separation from both phases. [Lelli–Stauffer 2024, §1.2](https://link.springer.com/article/10.1007/s00440-024-01262-8) reiterate the possible little-oh improvement over \(n^2/\mu\). We prove that improvement quantitatively for square-lattice **bond** percolation, for every coupled \(n\to\infty,\mu\to0\), and separation from the supercritical scale for a range of joint rates. The exact critical order remains open here. The same estimate improves the cited order-\(\mu\) lower bound on critical diffusivity in [Gu–Jiang–Peres–Shi–Wu–Yang, §1.1, (1.8)](https://arxiv.org/pdf/2407.15162#page=4). Their critical upper bound and sub/supercritical results are prior. The new lower bound on diffusivity and upper bound on the torus time arise from two separated mass reservoirs inside one cluster, not from a single long path.

## 1. Statements

On the square torus of side \(n\), each bond updates independently to Bernoulli \(1/2\) at rate \(0<\mu\le1\). The walk attempts a uniformly chosen nearest-neighbor bond at rate 1 and crosses exactly when that bond is open. Denote the worst deterministic-start joint TV mixing time at accuracy \(1/4\) by \(t_{\rm mix}\), and inverse joint spectral gap by \(t_{\rm rel}\). Let \(\pi_1(r)=\mathbb P_{1/2}(0\leftrightarrow\partial[-r,r]^2)\) for the lattice. Uniformly in the two parameters,
\[
   t_{\rm rel},\ t_{\rm mix}
      \ \le C\left[\frac{n^2}{\sqrt{\mu}}+\frac{1}{\mu\pi_1(n)}\right].
   \tag{1}
\]
For some fixed \(\delta>0\) and \(\alpha>0\) depending only on the classical square-lattice arm estimates,
\[
   t_{\rm mix}\ge c\max\!\left\{\frac{\log n}{\mu},
                \frac{n^2}{\,\mu^\delta+n^{-\alpha}}\right\},
   \qquad
   t_{\rm rel}\ge \frac{c n^2}{\mu^\delta+n^{-\alpha}} .
   \tag{2}
\]
In particular (1) is \(o(n^2/\mu)\). If also \(\mu\ge n^{-2}\), (2) is \(\omega(n^2+(\log n)/\mu)\), the [fixed supercritical worst-state order](peres-stauffer-steif-supercritical-optimal-annealed-mixing.md). The all-rate supercritical-side separation is not asserted.

On \(\mathbb Z^2\), start the edge process in its stationary product law. For every unit vector \(a\),
\[
    \sigma_a^2(\mu):=\lim_{t\to\infty}t^{-1}\mathbb E[(a\cdot X_t)^2]
                     \ \ge c\sqrt\mu.
   \tag{3}
\]
The usual total Euclidean variance is the sum of the two coordinate coefficients. The graph-distance-squared convention in Gu et al. is comparable; no exponent for an unmodified site-walk rule is asserted.

## 2. Two separated masses inside one confined cluster

We use standard Russo–Seymour–Welsh crossing and circuit estimates (see [Kesten, *Percolation Theory for Mathematicians*, Chapter 6](https://www.statslab.cam.ac.uk/~grg1000/books/kesten/kesten-book.html)); Harris association and the disjoint-occurrence bound; and the elementary one-arm consequences of these estimates. Write \(\pi_1(u,v)\) for the open annular arm probability. In particular \(\pi_1(u,v)\asymp\pi_1(v)/\pi_1(u)\), and for \(1\le u\le v\),
\[
  c(u/v)^{1/2}\le\frac{\pi_1(v)}{\pi_1(u)}
                     \le C(u/v)^\alpha
   \tag{4}
\]
for a fixed \(0<\alpha<1/2\). For clarity, the one-arm comparisons use an open intermediate circuit to glue the inner and outer arms and disjoint separated annuli for the reverse bound. Fixed-factor extension follows by the same circuit and RSW. The upper power follows from the independent opportunities for a blocking dual circuit in successive annuli. For the lower power, a square side-\(O(v)\) horizontal crossing meets the midline in one of \(O(v/u)\) intervals of length \(u\). Its two portions give disjoint open arms outside the corresponding radius-\(2u\) box to distance \(c v\). The disjoint-occurrence bound for each of those boxes and the positive crossing probability give \(\pi_1(2u,c v)\ge c'(u/v)^{1/2}\), yielding (4) by fixed-factor comparisons. Rounding finitely many short scales only changes constants. The moment scale \(M(r)=r^2\pi_1(r)\) is classical; see [Borgs–Chayes–Kesten–Spencer, *The birth of the infinite cluster*, §§2–3](https://cs.nyu.edu/~spencer/papers/borgs1.pdf). We give explicitly the localized, aligned two-reservoir property we use.

For each sufficiently large integer \(r\), take a tile of side \(24r+O(1)\). Inside it fix the two cores of radius \(r/8\) in sup norm centered at \((-4r,0)\) and \((4r,0)\) in tile-centered coordinates. With probability at least a constant \(c>0\) independent of \(r\), the tile contains one **full** open cluster \(C\) confined to the tile, with \(|C|\le C_0M(r)\), that contains at least \(c_0M(r)\) vertices in each core. The identical assertion holds with the axes exchanged.

To prove this, let \(Y\) count core vertices with an open arm to sup radius \(2r\) about that vertex. Its mean is comparable to \(M(r)\). For two vertices at distance \(u\) in the core, use disjoint radius-\(u/4\) initial arms about the two vertices and an outer arm about the first vertex from radius \(2u\) to \(r\), supported on a third disjoint edge set. Fixed-factor adjustments or a direct one-arm bound cover bounded \(u\). The probability of both vertex arms is at most \(C\pi_1(u)^2\pi_1(2u,r)\le C'\pi_1(u)\pi_1(r)\). By (4), \(\sum_{u\le r}u\pi_1(u)\le C r^2\pi_1(r)\). Thus \(\mathbb EY^2\le C M(r)^2\), and \(\mathbb P(Y\ge c_0 M(r))\ge c_1>0\) in each core.

Require an open circuit around each center in its square annulus of radii \(r/2,r\), and a horizontal open crossing of the rectangle from the left center's vertical line to the right center's vertical line with height \(r/2\) centered at height zero. The endpoints of that crossing are inside the two respective circuits, so the crossing meets and connects both circuits. Each arm counted in either core meets its own circuit. Both mass events, the circuits, and the crossing are increasing, and by RSW and Harris association their intersection has probability at least a fixed \(c_2>0\). They use only the centered radius-\(7r\) box. Independently require a closed dual circuit in the centered annulus from \(8r\) to \(10r\), which confines this entire cluster. Each vertex of this cluster is then in the radius-\(11r\) box and has an open arm of length \(r\), since the cluster meets both cores. The expected count of all such vertices is at most \(C M(r)\), whether or not the other events hold. A sufficiently large constant \(C_0\) makes the probability this count exceeds \(C_0M(r)\) smaller than half the preceding success probability. This proves the claimed property. On the torus, tiles of side at most \(n/3\) have exactly the lattice probabilities for all these tests, and distinct disjoint good tiles certify distinct full clusters. Independence between tiles is not needed.

Write \(\phi(x)=e^{i\theta\cdot x}\), where the frequency has largest absolute coordinate in the horizontal direction (otherwise swap axes). If \(|\theta|r\le c_3\) for a small fixed \(c_3>0\), every pair of points in opposite cores differs in phase by at least \(c|\theta|r\): the horizontal separation is at least \(7r\) and the transverse discrepancy at most \(r/4+O(1)\); the unwrapped phase is bounded above by a small constant. Consequently on every certified cluster,
\[
 \sum_{x\in C}|\phi(x)-\bar\phi_C|^2
       =\frac{1}{2|C|}\sum_{x,y\in C}|\phi(x)-\phi(y)|^2
       \ge c M(r)|\theta|^2 r^2 .
   \tag{5}
\]
The same bound for the affine function \(\phi(x)=a\cdot x\) holds with \(|\theta|\) replaced by \(|a|\), with no smallness condition.

## 3. Quantitative Fourier-sector estimate

Denote the rate-one-per-bond environmental energy by \(\mathcal E_{\rm b}\) and the open-walker energy by \(\mathcal E_{\rm o}\), so \(\mathcal E=\mu\mathcal E_{\rm b}+\mathcal E_{\rm o}\). The product heat-bath gap is 1. Both terms preserve the orthogonal Fourier sectors for simultaneous translations of the walker and environment. Specifically, with \(\tau_x\eta\) the translated configuration as seen from \(x\), these sectors are functions \(F(x,\eta)=e^{i\theta\cdot x}h(\tau_x\eta)\): make the coordinate change \((x,\eta)\mapsto(x,\tau_x\eta)\), preserving the stationary product law, then Fourier-expand in \(x\). The norm of one sector is \(\|h\|_{2,\nu}\), and the coefficients of the marginal average \(\mathbb E_\nu F(x,\eta)\) are the means \(m=\mathbb E_\nu h\).

Fix a nonzero frequency and normalize \(\|h\|_2=1\). If \(|m|^2<1/2\) then \(\mathcal E(F)\ge\mu/2\). Otherwise consider the difference \(F-m\phi\), of squared joint norm \(\operatorname{Var}_\nu h\le\mathcal E(F)/\mu\). In disjoint tiles of size \(O(r)\) that cover a fixed fraction of the torus, select one certified cluster in each good tile. For fixed \(\eta\) define the squared seminorm of a vertex function to be the sum over selected clusters of its within-cluster centered square sum, divided by \(n^2\). This is bounded by the squared vertex \(L^2\) norm. Any function \(H\) on a connected graph of size \(l\) satisfies \(\sum_{x\in C}|H(x)-\bar H_C|^2\le (l^2/2)\sum_{\{x,y\}\in E(C)}|H(x)-H(y)|^2\): choose an open path of length at most \(l\) for each pair and use Cauchy–Schwarz. Thus the expected squared seminorm of \(F\) is at most \(C M(r)^2\mathcal E_{\rm o}(F)\). The expected squared seminorm of \(\phi\) is at least \(cM(r)|\theta|^2\) by (5), the success probability, and at least \(c n^2/r^2\) tiles. The triangle inequality, squared and averaged, gives
\[
  c|m|^2M(r)|\theta|^2
       \le C\bigl(M(r)^2+\mu^{-1}\bigr)\mathcal E(F).
   \tag{6}
\]
This is valid when \(r\le c n\) and \(r|\theta|\le c_3\), uniformly in \(h\) and without conditioning \(h\) on the cluster events.

Choose the largest dyadic \(R_\mu\) with \(M(R_\mu)\le\mu^{-1/2}\), for \(\mu\) below a fixed small constant. Then \(M(R_\mu)\asymp\mu^{-1/2}\) since \(M(2r)\le4M(r)\) and \(M(r)\to\infty\). Let \(R=\min\{R_\mu,\lfloor c n\rfloor\}\) for small fixed \(c\); \(M(R)\asymp\min\{\mu^{-1/2},n^2\pi_1(n)\}\) by (4). In (6) take \(r\) comparable to \(\min\{R,c_3/|\theta|\}\) at those frequencies for which this is sufficiently large. By (4), \(\mu M(r)^2\le C\) and \(M(r)\ge c M(R)(r/R)^{2-\alpha}\). The missing higher frequencies have energy at least \(c\mu\) by the same one-edge comparison as in [the subcritical FK companion](lelli-stauffer-dynamical-random-cluster-full-subcritical-mixing.md), §2: compare the full walker gradient to the two flips and the open gradient. Then take the spatial average and use the unconstrained walk eigenvalue, bounded below at these frequencies, or use the environmental gap if \(|m|^2<1/2\).

More simply, label frequencies \(\theta=2\pi j/n\) by integer representatives. With \(\kappa=\mu M(R)/n^2\), all nonzero sector energies per unit squared norm are at least \(c\kappa |j|^\alpha\). For the low-frequency assertion use \(R\le c n\) and
\[
  |\theta|^2(1+|\theta|R)^{-(2-\alpha)}
           \ \ge c n^{-2}|j|^\alpha \qquad (|j|\ge1).
\]
For high frequencies, \(\kappa n^\alpha\le C\mu\) since \(M(R)\le C M(n)\) and \(\pi_1(n)\le C n^{-\alpha}\). The mean-zero constant Fourier sector has gap at least \(\mu\). These estimates prove the relaxation upper in (1). When \(\mu\) is bounded away from zero, the simple one-edge comparison gives the relaxation bound directly, and the same marginal repair and ordinary torus Nash smoothing as in the subcritical companion give its mixing counterpart. When \(n\) is bounded, the repaired density has bounded \(L^2\) norm and the one-edge gap suffices for both.

## 4. Worst-state TV and the other phase bound

Run the system for \(C\log n/\mu\), at which the environmental marginal is within \(1/16\) of product stationarity by refreshing all bonds. As in the FK companion §2, replace that marginal by exact stationarity keeping walker conditional laws; this costs at most \(1/16\) in TV after any further evolution. The new initial density \(f\) has \(\|f\|_2^2\le n^2\). At subsequent times \(V=\|f_t\|_2^2\) obeys \(-V'=2\mathcal E(f_t)\). If the conditional environmental variance is at least \(V/2\), the energy is at least \(\mu V/2\). Otherwise \(g(x)=\mathbb E_\nu f_t(x,\eta)\) has squared norm at least \(V/2\) and each of its normalized Fourier coefficients is at most 1, since it is a probability density. For \(V\) above a fixed threshold, the number of frequencies up to a sufficiently small multiple of \(\sqrt V\) is at most \(V/4\). The higher coefficients of \(g\) therefore carry square mass at least \(V/4\). The sector bound and \(|m_j|^2\le\|h_j\|^2\) give energy at least \(c\kappa V^{1+\alpha/2}\). Thus the time to reach a bounded \(V\) is bounded by integrating
\[
   -V'\ge cV\min\{\mu,\kappa V^{\alpha/2}\}.
\]
It is at most \(C[(\log n)/\mu+\kappa^{-1}]\). The joint gap then gives a further \(O(\kappa^{-1})\) to reach TV \(1/16\). Because \(M(R)\le C n^2\pi_1(n)\), (4) implies \(\kappa^{-1}\ge c n^\alpha/\mu\), absorbing the environmental terms. This proves (1).

For (2), put \(\phi(x)=e^{2\pi i x_1/n}\) and construct the following trial function on joint states: replace \(\phi(x)\) by its average over the full cluster \(C(x)\) if that cluster's torus sup-metric diameter is at most \(r\), and otherwise leave it as \(\phi(x)\). Write this function \(F\). It has a nonzero translation character, so joint mean zero, and \(|F(x,\eta)-\phi(x)|\le C r/n\) pointwise. Choose \(r\le c n\) so \(\|F\|_2\ge1/2\). Its open gradient vanishes on the small clusters, and on larger clusters it is simply the phase gradient with absolute value \(O(n^{-1})\). Large diameter forces a radius-\(r/2\) arm from every vertex of that cluster; for \(r\le c n\) this is a lattice event. Therefore \(\mathcal E_{\rm o}(F)\le C n^{-2}\pi_1(r/2)\). A flip can change \(F(x,\cdot)\) only if it changes the root cluster and at least one of the old and new clusters is small. A changed edge then touches this small cluster, so has an endpoint within radius \(r\) of \(x\). There are \(O(r^2)\) such bonds, each changing \(F\) by at most \(C r/n\). Hence \(\mu\mathcal E_{\rm b}(F)\le C\mu n^{-2}r^4\). Taking \(r\) comparable to \(\min\{c n,\mu^{-1/(4+\alpha)}\}\) in the Rayleigh quotient gives the asserted gap upper with \(\delta=\alpha/(4+\alpha)\). The eigenfunction TV lower gives \(t_{\rm mix}\ge(\log 2)t_{\rm rel}\).

Separately, starting the bonds all closed, the marginal bond count is a sum of independent Bernoulli variables of parameter \(\tfrac12(1-e^{-\mu t})\). At \(t\le c(\log n)/\mu\) for fixed \(c<1\), its mean differs from stationarity by much more than either standard deviation, establishing the environmental lower by Chebyshev. When \(\mu\to0,\ \mu\ge n^{-2}\), the ratio of \(n^2/(\mu^\delta+n^{-\alpha})\) to both \(n^2\) and \((\log n)/\mu\) diverges: in the latter comparison \(\delta<\alpha/2\) lets us absorb \(n^{-\alpha}\) into \(\mu^\delta\), and \(\mu^{1-\delta}n^2/\log n\ge n^{2\delta}/\log n\).

## 5. Infinite-space consequence

For a mean-zero corrector \(h\in L^2(\nu)\), let \(H(x,\eta)=a\cdot x+h(\tau_x\eta)\), where \(\nu\) is product stationary bond law. Write \(\mathcal J_a(h)\) for the sum of the stationary rate-weighted squared increments of \(H\) under walk and bond flips per root site. This is the usual variance variational functional; factors of two relative to the Dirichlet form are immaterial for our lower bound. To recall the justification, the environment seen from the walker has a reversible generator, with gap at least \(\mu\) on mean-zero functions by the independent bond refreshes. The bounded mean-zero local drift \(j(\eta)=\tfrac14\sum_{|e|=1}\eta_{0e}\,a\cdot e\) has a mean-zero \(L^2\) Poisson solution \((-L)h=j\). It minimizes the increment quadratic functional by reversibility and the Poisson equation. The corrected displacement is a square-integrable martingale, with stationary expected bracket \(t\mathcal J_a(h)\); the corrector difference has uniformly bounded second moment. This proves the variance limit equals \(\inf_h\mathcal J_a(h)\), first on the form core and then on the form domain. Stationarity of the seen environment holds from the prescribed stationary initial environment by the shifts and uniform symmetric bond rates.

Apply the same seminorm argument as in (6) in a single tile, dividing the centered square sum by the tile volume. The affine phase version of (5) gives expected squared seminorm at least \(c M(r)|a|^2\). The energy term is at most \(C M(r)^2\mathcal J_a(h)\), by the path bound and translation invariance of the increment expectation along edges in the tile. The corrector difference term is at most \(\operatorname{Var}_\nu h\le C\mathcal J_a(h)/\mu\) by the product gap. Thus
\[
       \mathcal J_a(h)\ \ge\ c\,
       \frac{M(r)|a|^2}{M(r)^2+\mu^{-1}} .
\]
Choose \(r=R_\mu\), or a fixed large \(r\) for \(\mu\) bounded away from zero. This proves (3). In particular \(\sigma_a^2(\mu)/\mu\to\infty\) at criticality. This is a lower bound, not an identification of the critical exponent or a claim that the finite- and infinite-volume joint limits commute.
