# Long-range compulsive gamblers: the density exponent and the measure-process scaling limit

Let one unit of wealth initially sit at each site of \(\mathbb Z^d\), \(d\ge1\). Sites \(x\ne y\) meet at independent Poisson rates \(\|x-y\|^{-\alpha}\), where \(\alpha>d\) and \(\|\cdot\|\) is the Euclidean norm. While both are solvent a meeting transfers the entire combined wealth to one of them, with winning probability proportional to its current wealth (the fair game). Let \(Z_x(t)\) denote wealth and \(\rho(t)=\Pr(Z_0(t)>0)\).

**Theorem.** There are \(0<c<C<\infty\) depending only on \(d,\alpha\) such that
\[
 c(1+t)^{-d/\alpha}\le\rho(t)\le C(1+t)^{-d/\alpha}.
 \tag{1}
\]
Write \(\mathcal M_{\rm loc}\) for the positive Radon measures on \(\mathbb R^d\) with the vague topology. For every \(T<\infty\), the rescaled wealth processes
\[
 \mu^R_t=R^{-d}\sum_{x\in\mathbb Z^d}Z_x(R^\alpha t)\,\delta_{x/R},
 \qquad 0\le t\le T,
 \tag{2}
\]
converge in law, as \(R\to\infty\), in \(D([0,T],\mathcal M_{\rm loc})\) with its \(J_1\) topology. The consistent limit \(\mu\) starts at Lebesgue measure. Almost surely its support is locally finite at **all** positive times, with the number of support points in any bounded open set uniformly bounded on each compact time interval avoiding zero. The limit is translation invariant, with
\[
 (\mu_t)_{t\ge0}\ \overset d=\ \big(a^{-d}(D_{1/a})_\#\mu_{a^\alpha t}\big)_{t\ge0}
 \quad(a>0),
 \tag{3}
\]
where \(D_b(x)=bx\). Its mean at every time is Lebesgue measure. One construction in finite-dimensional law is to take a marked Poisson cloud of intensity \(dx\,du\) on \(\mathbb R^d\times(0,\infty)\), keep labels \(u\le \Lambda\), give each kept point mass \(1/\Lambda\), and use the same fixed-rate spatial meetings and smaller-label winner rule. Then send \(\Lambda\to\infty\). The construction below makes precise the local well-posedness and the approximation by these cutoffs.

This proves the density-order prediction and the existence of a locally finite-support measure-process limit in [Aldous–Lanoue–Salez, EJP 2015, §4, “Infinite discrete space”, pp. 17–18, (4.1)–(4.2)](https://www.stat.berkeley.edu/users/aldous/Papers/me141.pdf#page=17). Their separate conjectural limiting law for the wealth of a typical **solvent** site, the exact density prefactor, and the torus fixation problem are not asserted. A limit of wealth measures can lose sites with asymptotically vanishing wealth.

## 1. Local construction and density

Use independent continuous uniform priorities \(U_x\in(0,1)\), identifying each initial unit with its priority. A solvent site always retains its own priority as the minimum among the tokens it owns. At a meeting the smaller priority wins. On finite graphs this is exactly the token construction of [ALS Corollary 2.5, p. 8](https://www.stat.berkeley.edu/users/aldous/Papers/me141.pdf#page=8); equivalently the law of the wealth process together with its meeting clocks is the fair game law. We can use all Poisson clocks, or only their first points: if either site is already insolvent at the first meeting it remains so, and if both are solvent one becomes insolvent at that meeting.

For clarity about infinite systems, a finite-window state history up to time \(T\) can be found by tracing the backward dependencies of first meetings. Any site in this dependency set is reached by a path whose clock times strictly decrease in \((0,T]\). Loops along the path can be erased while preserving the endpoints and temporal order. At each site the number of incident meetings by \(T\) is finite a.s. because the summed rate is finite. Take a fixed starting site. The expected number of simple ordered-time paths of length \(m\) is at most
\[
 \frac{1}{m!}\left(\sum_{z\ne0}(1-e^{-T\|z\|^{-\alpha}})\right)^m .
 \tag{4}
\]
Indeed along a simple path the edge times are independent; sum over the displacements, dropping the distinct-vertex restrictions after replacing the summands by products of independent one-edge time laws. The \(m\) integrated edge-time measures on \((0,T]\) are identical and nonatomic, so the ordering costs \(1/m!\). Thus almost surely there are no arbitrarily long simple ordered paths from the root, and its finitely branching backward influence set is finite. This holds for all sites and integer horizons at once. Finite-box constructions stabilize on every local sample and give the infinite process; this works both with assigned priorities and with fresh fair game marks. In particular the finite priority equivalence passes to the infinite process. Rates only change by a deterministic factor under (2).

Let
\[
 K_t(z)=1-e^{-t\|z\|^{-\alpha}}\quad (z\ne0),\qquad q=d/\alpha\in(0,1).
\]
A repeatedly used shell bound, uniform in \(R\ge1,\ t>0\), is
\[
 R^{-d}\sum_{z\in R^{-1}\mathbb Z^d\setminus\{0\}} K_t(z)\le C t^q,
 \qquad
 R^{-d}\sum_{\|z\|>B} K_t(z)\le C t B^{d-\alpha}\quad(B\ge1).
 \tag{5}
\]
Split at radius \(t^{1/\alpha}\), using \(1-e^{-v}\le\min(1,v)\) and count by lattice shells. If \(Rt^{1/\alpha}<1\), the whole unnormalized sum is at most \(C t R^\alpha\le C R^d t^q\). The same tail integral bounds hold for Lebesgue measure.

For the lower bound in (1), if the origin's priority is the minimum among the origin and all its meeting partners by \(t\), it cannot have lost. Conditional on the meeting clocks this has probability \(1/(1+N)\), where \(N\) is the number of distinct partners. Jensen and (5) give
\(\rho(t)\ge(1+\sum_{z\ne0}K_t(z))^{-1}\).
For the upper bound put \(R=\lceil t^{1/\alpha}\rceil\) for \(t\ge1\), and look at the number \(L(s)\) of solvent sites in a cube of \(R^d\) lattice sites. Whenever \(L\) equals \(l\), its downward rate from internal meetings is at least \(\gamma\binom l2\), where \(\gamma=(\sqrt d R)^{-\alpha}\); outside meetings cannot increase it. Thus \(m(s)=\mathbb E L(s)\) obeys \(m'\le-\gamma m(m-1)/2\) a.e. when \(m>1\). Integrating the reciprocal of \(m-1\) gives \(m(t)\le1+2/(\gamma t)\). Translation invariance gives \(R^d\rho(t)=m(t)=O(1)\). The range \(0\le t\le1\) follows from the lower bound and \(\rho\le1\). This is the local pure-death comparison of ALS Lemma 2.2 applied inside a cube with additional losses at its boundary.

## 2. Poisson cutoffs and uniqueness of the limiting finite-dimensional laws

At scale \(R\), mark site \(x/R\) with label \(R^d U_x\) and keep labels at most \(\Lambda\), taking \(R^d\ge\Lambda\). Denote the measure of low tokens after coalescing by \(\mu^{R,\Lambda}\), with each low token given weight \(1/\Lambda\). This is equivalently the process run on the kept sites alone with the inherited priorities and meeting times: a low token can never join a stack having no low token, and meetings with stacks having none do not alter the low-token counts or their locations. The rescaled meeting rate is exactly \(\|x/R-y/R\|^{-\alpha}\), independent of \(R\) in spatial coordinates.

For fixed \(\Lambda\), the marked grid thinning converges locally to the Poisson cloud of intensity \(dx\,du\) on labels \(0<u\le\Lambda\). This follows, for example, by multiplying the independent one-site Laplace factors and applying Riemann sums, using that the site survival probability is \(\Lambda R^{-d}\) and its conditional mark is uniform on \((0,\Lambda)\). We now check that restricting to bounded windows preserves the relevant dynamics in this local convergence. For the continuum cloud the Palm version of (4) is bounded by
\[
 \frac{\big(\Lambda\int_{\mathbb R^d} K_T(z)\,dz\big)^m}{m!};
 \tag{6}
\]
use the Poisson factorial moment formula for the \(m\) distinct vertices, and change variables from positions to spatial displacements. The one-edge measure integrated over displacement is finite by (5), and nonatomic by the continuous exponential law; thus the same factorial proves local well-posedness. At the thinned grid a kept Palm root has the bound in (6) with \(\Lambda\int\) replaced by \(\Lambda R^{-d}\sum\), uniformly bounded by (5). The expected number of starting low sites in any fixed compact spatial window is uniformly bounded for fixed \(\Lambda\). A dependency path of length at least \(m\) entails one of length \(m\), so such long paths can be discarded uniformly, as \(m\to\infty\). On paths of length less than \(m\), escape past a distant window forces a displacement of at least order \(B/m\); discarding the time order and using the uniform tail bound in (5) on that one displacement makes their expected number tend to zero as \(B\to\infty\), with \(m\) fixed. These arguments localize the entire window's history through \(T\). Infinite numbers of meetings elsewhere are irrelevant.

In a finite spatial box, the thinned marked point set and its independent clock multipliers (mean-one exponentials multiplied by the distance to the power \(\alpha\)) converge to those of the Poisson sample. Almost surely in the limit the sites and priorities are distinct, first meeting times are distinct, and none equals a prescribed deterministic positive test time. This yields convergence of the local low-token test integrals at every finite collection of such times. By localization the same is true without the box. It also holds jointly for finitely many different cutoffs by coupling all through the largest cutoff, since there is almost surely no point at any of those priority boundaries.

The approximation of the original wealth by low tokens uses more than the stability of the smaller-priority rule. In a finite box, conditional on the wealth configuration at time \(t\), the sets of ranks allocated to the stacks are uniformly distributed among partitions of the stated sizes, by [ALS Lemma 2.6, p. 8](https://www.stat.berkeley.edu/users/aldous/Papers/me141.pdf#page=8). The sorted values of the i.i.d. uniform priorities are independent of their permutation and of the clocks, hence also independent of that wealth history and the ranks allocated at time \(t\). Thus the numbers of low tokens in the stacks, conditionally on their sizes, have independent binomial distributions with success probability \(p=\Lambda/R^d\). More explicitly, a uniform partition of the ranks of an independent vector of uniform order statistics produces the same distribution of value-sets as splitting a vector of i.i.d. uniform values into the given blocks. This includes stacks outside the test window; conditioning does not introduce a bias from the original sample or the choice of cutoff. For \(g\in C_c(\mathbb R^d)\), the conditional expectation of \(\mu^{R,\Lambda}_t(g)\) is then \(\mu^R_t(g)\). With mean wealth 1 at every unscaled site, the conditional binomial variances give the unconditional bound
\[
 \mathbb E|\mu^{R,\Lambda}_t(g)-\mu^R_t(g)|^2
             \le \frac1\Lambda R^{-d}\sum_x g(x/R)^2
             \le C_g/\Lambda .
 \tag{7}
\]
For fixed \(R\), finite-box joint local stabilization of the two processes and Fatou give (7) on the full lattice. No infinite-volume exchangeable permutation is being assumed.

At any finite list of times and test functions the continuum cutoff vectors are Cauchy in \(L^2\) on the common marked-cloud coupling. Indeed, compare two cutoffs using (7) and the full lattice vector as intermediary, then pass to the joint cutoff limit by the lower semicontinuity bound for the expected squared difference. Thus their distance in \(L^2\) is bounded by \(C(\Lambda^{-1/2}+(\Lambda')^{-1/2})\). Approximating the full lattice vectors by (7), and taking the fixed-cutoff limit first, identifies a unique limiting law for each finite collection of test integrals. In particular this is an actual finite-dimensional limit, not a subsequence-specific construction.

## 3. \(J_1\) tightness for the full lattice processes

For use in the proof, the standard martingale moments (finite-volume [ALS Lemma 2.7, p. 9](https://www.stat.berkeley.edu/users/aldous/Papers/me141.pdf#page=9)) include
\[
 \mathbb E Z_x(u)=1,\qquad
 \mathbb E[Z_x(u)Z_y(u)]=e^{-u\|x-y\|^{-\alpha}}\quad(x\ne y).
 \tag{8}
\]
The latter can also be seen by omitting their edge: without it their product is a mean-one martingale, and with it their product vanishes forever after its first ring. These identities pass from finite boxes by stabilization and uniform integrability for each fixed physical horizon. For instance a game with wealths \(a,b\) gives conditional third-moment increment \(2a^2b+ab^2\) to the first site's cube, bounded by \(3(a^3+b^3)\). The uniform bound on the sum of rates and Gronwall bound the finite-volume third moments uniformly in volume at fixed time. The same argument applies for every fixed \(R\); no uniform-in-\(R\) third moment is required.

Each \(M^R_t=\mu^R_t(g)\) is a square-integrable martingale in the fair game filtration. The jump from meeting \(x,y\) has conditional mean zero and conditional second moment \(R^{-2d}(g(x/R)-g(y/R))^2Z_x Z_y\), since the losing amount is \(b\) with probability \(a/(a+b)\) or \(a\) with probability \(b/(a+b)\). For an arbitrary fixed subcollection of edges, the sum of its jumps alone is therefore a martingale, with expected bracket given by summing that expression against the rescaled rates and integrating. At fixed \(R\) a compact test has only finitely many incident Poisson rings through each finite horizon, and (8) makes the bracket integrable. In particular with \(\nu^R_{xy}=\|(x-y)/R\|^{-\alpha}\), for \(0\le s\le t\le T\),
\[
 \mathbb E|M^R_t-M^R_s|^2
 =R^{-2d}\sum_{\{x,y\}} (g(x/R)-g(y/R))^2
           \left(e^{-s\nu^R_{xy}}-e^{-t\nu^R_{xy}}\right)
 \le C_g(t-s)^q .
 \tag{9}
\]
Only edges incident to the fixed compact support contribute; the last estimate uses (5). The same bounds for several tests hold by componentwise sums.

We prove tightness jointly for any finite vector of compact tests, with common time changes. First choose a small \(\varepsilon>0\). Doob's inequality with (9) makes their oscillations on \([0,\varepsilon]\) uniformly small in probability, with second-moment bound \(C\varepsilon^q\). For a ball of radius \(B\) containing all supports well inside it, discard after \(\varepsilon\) the martingale sums of jumps from edges with an endpoint outside the ball. Their brackets are bounded in expectation by \(C_T B^{d-\alpha}\), since each nonzero edge contribution stretches from a fixed support to distance of order \(B\), and (8) is at most 1. Doob again controls the discarded sums uniformly on \([\varepsilon,T]\).

For the remaining internal jumps, the expected number of solvent sites in the ball at time \(\varepsilon/2\) is at most \(C_B\varepsilon^{-q}\) by (1) and lattice counting. First bound this number by a fixed \(K\) outside a small-probability event. Given that history, if any pair of these sites at scaled distance less than \(\delta\) remains simultaneously solvent at time \(\varepsilon\), they cannot have met during \((\varepsilon/2,\varepsilon]\). The conditional probability of such a pair is at most
\(K^2 e^{-(\varepsilon/2)\delta^{-\alpha}}\).
Here memorylessness concerns actual future Poisson clocks, not clocks chosen after truncating by any priority. Thus with arbitrarily high probability, the active sites in the ball at time \(\varepsilon\) are at most \(K\) and mutually at distance at least a fixed \(\delta>0\). No new site can become solvent. Conditional on the time-\(\varepsilon\) history on this good event, the internal jumps before \(T\) are contained among the future rings of the fixed set of pairs of those sites, of total rate at most \(K^2\delta^{-\alpha}\). With high probability their ring times are bounded away from one another and from \(T\) by a sufficiently small chosen amount, uniformly in \(R\). For example the probabilities of a pair in separation \(h\) and a ring within \(h\) of \(T\) are bounded by the Poisson factorial moment and first moment, respectively, both \(O(h)\) at this fixed rate. There are at most \(K\) actual internal jumps, each killing one of the original sites within the ball.

A concrete approximation to the vector path is constant equal to its time-\(\varepsilon\) value through \(\varepsilon\), and then adds just these internal jumps. Its uniform error is small in probability by the two Doob estimates. Its supremum is tight, using either those estimates and (9) or the resulting tight supremum of the original vector. Bounded piecewise constant vectors with a bounded number of jumps separated from each other and from 0 and \(T\) form a relatively compact set in \(J_1\): parametrize by their times and levels and take convergent subsequences, allowing jumps to vanish. Equivalently their \(J_1\) oscillation modulus on sufficiently short mesh scale is zero. These approximations with arbitrarily small error prove joint \(J_1\) tightness for the vector of tests.

For the passage to measures, take nonnegative compact cutoffs \(\chi_j\ge1\) on the ball of radius \(j\). The \(\mu^R(\chi_j)\) are nonnegative martingales and their initial means are uniformly bounded for each \(j\). For any desired error, the martingale maximal inequality and a summable union bound put the entire path in a common compact set of locally bounded measures, specified by upper bounds on these cutoff integrals. A countable dense family of compact tests including the \(\chi_j\) metrizes vague convergence by weighted truncated test differences. On that compact set its \(J_1\) oscillation modulus is controlled by the corresponding modulus for a finite vector of tests plus the tail of the metric sum. Joint vector tightness therefore proves tightness in \(D([0,T],\mathcal M_{\rm loc})\). This is the usual compact containment plus oscillation criterion; the finite-vector argument was joint, so it never assumes independent time changes for individual tests.

No subsequential limit has a discontinuity at any prescribed deterministic time: apply Doob to (9) on a shrinking deterministic interval around that time, for the countable test family, and use time changes in a convergent \(J_1\) subsequence. A jump in a test would force comparable oscillation of the approximants on the enclosing intervals. The same one-sided estimate treats \(T\). Thus the finite-dimensional laws identified in §2 determine the law of every subsequential path limit. This proves convergence of (2). Its initial value follows by Riemann sums. Uniform second moments from (9) pass the means of compact test integrals to the limit. The common Poisson construction makes the finite-dimensional laws translation invariant; (3) follows already by comparing the two lattice scalings \(R\) and \(aR\).

Finally fix a bounded open set \(W\), \(0<a<T\). By (1), at time \(a\) the expected number of solvent lattice sites in \(W\) is uniformly bounded after scaling, hence the same bound controls the tail of the supremum of that number over \([a,T]\) (there is no revival). The class of vague measure paths with at most \(K\) support points in \(W\) at every time of \([a,T]\) is \(J_1\)-closed. The static condition is closed because \(K+1\) distinct support points in open \(W\) have disjoint open neighborhoods with positive mass. Apply time changes for \(t>a\), and then right continuity at \(a\). The closed-set bound gives the same \(O(1/K)\) exception for the limit. Take countably many \(W,a,T\) and let \(K\to\infty\). This proves the stated local finite-support property, including all times away from zero, not only fixed-time atom bounds.

**Prior boundary.** [Lanoue, *The Metric Coalescent*, 2014](https://arxiv.org/abs/1406.1131) constructs a Feller process from arbitrary Borel **probability** measures on suitable spaces, using the token cutoff method. It does not directly cover the infinite-total-mass initial state here, nor the long-range lattice J1 limit; its separate finite-volume small-time marked-Poisson question (Open Problem 4) is not claimed here. The finite rank-exchangeability, second-moment, and death comparison inputs above are explicitly credited to ALS. Targeted searches did not locate an exact prior proof of the infinite-lattice density-order prediction or of this weighted path limit. We use only \(\alpha>d\); the original torus mean fixation estimate has a different scope.
