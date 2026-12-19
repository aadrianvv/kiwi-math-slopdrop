# Quantitative anti-concentration for ranked critical percolation masses

This sharp-to-logarithms local bound is a companion to [the simultaneous reservoir and joint density theorem](camia-conijn-kiss-joint-critical-percolation-cluster-mass-densities.md). We use its critical triangular site model in the square, \(a=5/48\), \(d=2-a\), \(s_R\asymp R^d\), and the same exact mass convention from Camia–Conijn–Kiss. Let \(v_1,\ldots,v_k\) be the masses of any measurable selection of distinct positive clusters; one selection is the \(k\) largest clusters. Fix \(\varepsilon>0\). For any set of mass vectors on the finite-mesh grid with \(J\ge1\) lattice vectors and \(q=J/s_R^k\le1\), we have, uniformly for large \(R\),
\[
 \mathbb P\big(\text{some ordered tuple of distinct clusters has its mass vector in the set and each mass}\ge\varepsilon\big)
 \le C_{k,\varepsilon}\,q[\log(e/q)]^{4k/d}. \tag{1}
\]
In particular a fixed positive-mass rank vector has lattice probabilities at most \(C_{k,\varepsilon}s_R^{-k}(\log R)^{4k/d}\), without any rank-exterior-measurability assumption. The continuum version of (1) holds with \(q\) the Lebesgue measure of a deterministic Borel set. The mass-restricted density \(f\) of any such continuum selection therefore satisfies
\[
  \int_{\mathbb R^k} f(v)\exp\big(c_{k,\varepsilon} f(v)^{d/(4k)}\big)\,dv<\infty .
 \tag{2}
\]
In (2) \(f\) is the subprobability density on the event that the selected masses are all at least \(\varepsilon\); the unrestricted density is in \(L^p\) on every region bounded away from zero in each coordinate, for every finite \(p\). This is an upper bound and does not assert a log factor is necessary or a ranked local limit. The earlier macroscopic gap and no-atom results of [van den Berg–Conijn](https://arxiv.org/abs/1310.2019) and [Camia–Conijn–Kiss](https://arxiv.org/pdf/1507.01371#page=9) remain the prior baseline. The new ingredient beyond the exact tagged result is a uniform exponentially good cutoff geometry.

## 1. Two exponential arm-count bounds

Work for the estimates in unit-lattice coordinates, with the rescaled versions of sets explicitly indicated. Given a set of sites \(U\) and radius \(r\), let \(Z(U,r)\) count its vertices with an open arm to radius \(r\) in the full plane. The constants in the following estimates are independent of \(R,r,\delta\) in the stated ranges. First, for \(r\ge1\), if \(U\) lies in a box of radius \(C_0 r\), then
\[
  \mathbb E\exp(c_0 Z(U,r)/r^d)\le C_1 . \tag{3}
\]
Second, let \(U\) be the sites whose rescaled positions lie in the \(20\delta\)-collar of the square boundary, where \(\delta R\ge C_0\) and \(\delta>0\) is small. For \(r\asymp \sqrt\delta\,R\),
\[
  \mathbb E\exp\!\left(c_2\,Z(U,r)/(s_R\delta^{d/2})\right)\le C_2 .
 \tag{4}
\]

Here are bounds uniform in moment order, which matter for the exponential probabilities. For \(m\) distinct sites \(x_i\), require disjoint local arms of radii \(\min(r,\tfrac14\min_{j\ne i}\|x_i-x_j\|)\), rounded down; a bounded or zero radius uses only the trivial upper bound. The probability of the joint event is at most the product of their one-arm upper bounds. Use scale \(H=r\) in (3) and scale \(H=R\) in (4), and expand the nearest-neighbor upper bound as
\[
 C^m r^{-am}
 \prod_{i=1}^{m}\left(1+\sum_{j\ne i}(\|x_i-x_j\|/H+H^{-1})^{-a}\right). \tag{5}
\]
For \(r\le H\), (5) follows termwise by comparing the cutoff and all pair distances; bounded factors in the choice of \(r\) change only \(C\). In the \(H^{-2}\) counting measure over sites, every row of the kernel has \(L^1\) norm and squared \(L^2\) norm at most a constant in (3). In (4) both bounds are \(C\delta\), uniformly in the source row. Indeed the four strips have bounded tangential length and transverse width \(O(\delta)\); the one-dimensional tangential singularity of power \(2a<1\) has bounded integral uniformly in the source. For the discrete estimate, thicken the strips by \(O(R^{-1})\) and compare the regularized kernel with its value throughout each lattice cell; the thickening is \(O(\delta)\) in this range. Similarly the total \(H^{-2}\) measure of \(U\) is bounded or \(O(\delta)\), respectively.

Each of the at most \((m+1)^m\) expanded terms in (5) is a product on a directed graph with at most one outgoing edge at every vertex. Remove incoming leaves by the row \(L^1\) bound, and at a directed cycle integrate one vertex by Cauchy–Schwarz on its two incident kernels (this also treats a two-cycle), after which the remaining chain can be summed by row bounds. A terminal isolated vertex uses the total measure bound. Since the kernel is symmetric, row bounds apply in either direction. Thus the factorial moments of \(Z(U,r)\) are bounded by \(m!(C r^d)^m\) in (3), and by \(m!(C R^2 r^{-a}\delta)^m\) in (4), using \((m+1)^m\le C^m m!\). The latter scale is \(\asymp s_R\delta^{1-a/2}=s_R\delta^{d/2}\). Summing the factorial moment generating function with argument \(e^{c/\mathrm{scale}}-1\) proves (3)–(4) for small positive \(c\); the scales are at least a constant when \(\delta R\ge C_0\). Larger constants in the fixed box-to-arm or collar widths do not affect these conclusions.

## 2. A cutoff event that covers every large tuple

Uniformly for \(C_0/R\le\delta\le\delta_0(k,\varepsilon)\), except on an event of probability at most \(C e^{-c\delta^{-d/2}}\), the following three properties hold:
1. Every cluster of mass at least \(\varepsilon\) has diameter at least \(\sqrt\delta\).
2. The normalized mass from vertices with arm radius \(\sqrt\delta R/4\) in the \(20\delta\)-collar of the square boundary is at most \(\varepsilon/4\).
3. In every \(20\delta\)-ball (rescaled coordinates), the normalized mass from vertices with that arm radius is at most \(\varepsilon/(4k)\).

For property 1, use dyadic sizes \(s\le\sqrt\delta R\) in lattice units. A cluster with diameter between \(s/2\) and \(s\) lies in one of \(O((R/s)^2)\) boxes of radius a fixed multiple of \(s\) from a regular net; each of its vertices has an arm of length \(s/4\) because at least one endpoint of a diameter is that far away. An enclosing box thus has \(Z(U,s/4)\ge\varepsilon s_R\). For \(s\) bounded this is impossible at large \(R\); otherwise (3) gives probability \(C\exp[-c\varepsilon(R/s)^d]\) per box. Summing over the dyadic scales and boxes gives \(C e^{-c'\delta^{-d/2}}\). Property 2 follows from (4). For property 3 cover all the stated balls by a regular net of \(O(\delta^{-2})\) slightly enlarged balls. Shorten the tested arm to \(\delta R/4\), which is allowed for small \(\delta\). Applying (3) with scale comparable to \(\delta R\) gives a per-box bound \(C e^{-c(\varepsilon/k)\delta^{-d}}\), hence again the claimed weaker bound after the net union. All arm counts may use the full plane: this only overcounts possible vertices of the restricted-square clusters.

On this good event, for any ordered tuple of distinct clusters of masses at least \(\varepsilon\), choose tags sequentially in the respective cluster measures. Exclude the \(20\delta\)-collar and the \(20\delta\)-balls about previously chosen tags. Every vertex of such a cluster has the tested \(\sqrt\delta R/4\)-arm; thus these exclusions lose at most \(\varepsilon/4+(k-1)\varepsilon/(4k)<\varepsilon/2\) of its normalized mass. Also every tag's radius in its own cluster is at least \(\sqrt\delta/2>2\delta\), for the stipulated small \(\delta\). In the companion's formula (1) take \(h\) between zero and one, equal to one on the allowed separated positions and supported on its \(10\delta\)-admissible set. All these selected tuples have weight integrand one. The available tag product mass by successive integration is at least \((\varepsilon/2)^k\). Thus the companion factorial measure dominates the probability of *any* large mass tuple event on the good event, with factor \((2/\varepsilon)^k\).

## 3. Finite-lattice and continuum consequences

The companion's estimates (5)–(6), with \(b\asymp\delta R\), give the Fourier upper bound
\[
  |\widehat\nu_R(\xi)|\le C_k\delta^{-ak}\exp(-c\delta\sum_i|\xi_i|^{1/d}),
       \qquad |\xi_i|\le \pi s_R
\]
uniformly here (\(\|h\|_\infty\le1\)). Its integrated bound is \(C_k\delta^{-(a+d)k}=C_k\delta^{-2k}\), giving \(\nu_R(\{\mathbf n/s_R\})\le C_k\delta^{-2k}s_R^{-k}\) even at exact integers. Consequently the probability on the left of (1) is at most
\[
 C_{k,\varepsilon}\big(\delta^{-2k}q+e^{-c_{k,\varepsilon}\delta^{-d/2}}\big). \tag{6}
\]
For \(q\) small choose \(\delta=(c'/\log(1/q))^{2/d}\), with \(c'\) sufficiently small; for \(q\) bounded away from zero use the trivial probability bound. Since the smallest nonzero \(q\) is \(s_R^{-k}\), this choice has \(\delta R\ge C_0\) for all large \(R\). Substitution into (6) proves (1).

To pass to continuum tuples, start with a bounded open finite union of rectangles and masses \(>\varepsilon/2\). The grid cardinality divided by \(s_R^k\) tends to its Lebesgue measure. For each fixed diameter cutoff below the carrier diameters of a realized tuple, the simultaneous CCK ensemble coupling matches the clusters and masses in probability. On an almost surely converging further subsequence, any continuum tuple in the open mass event then has a corresponding lattice tuple in that event eventually. Fatou and countable exhaustion of positive carrier diameters transfer (1), with the constant for \(\varepsilon/2\), to events of masses at least \(\varepsilon\). Exhaust any open set of measure at most one by increasing finite unions of open rectangles, and use Lebesgue outer regularity for Borel sets. Larger sets have the trivial bound. This establishes the assertion for actual ranked masses and for any other measurable selection of distinct positive-mass continuum clusters.

Let \(f\) be the subprobability density restricted to masses at least \(\varepsilon\). For \(E_t=\{f>t\}\) and \(q=|E_t|>0\), \(t q\le\int_{E_t} f\le C q[\log(e/q)]^{4k/d}\). Since \(q\le1/t\), this gives \(q\le C'e^{-c' t^{d/(4k)}}\) for all large \(t\), and applying (1) once more gives the same stretched-exponential upper bound, with new constants, on \(\int_{E_t} f\). Integrate this tail under the subprobability with density \(f\) to obtain (2).
