# The stochastic short–long torus: an exact front profile and a sharp completion law

Research draft, 19 December 2026. This is a mathematical first-passage growth model on a finite graph.

Aldous [*When Knowing Early Matters*, §6.2, equations (35)–(37)](https://www.stat.berkeley.edu/~aldous/Papers/me131.pdf#page=17) proposed a deterministic profile up to time shift for genuine stochastic nearest-neighbor first-passage percolation with sparse uniform long contacts on the square torus. His [2013 Bernoulli survey, §7.5](https://www.stat.berkeley.edu/~aldous/Papers/me135.pdf#page=23) repeats the proposed profile. [Chatterjee–Durrett (2011), pp. 2447–2448](https://arxiv.org/pdf/1005.1608#page=2) explicitly replace the discrete random local spread by deterministically growing round disks, point out that both local randomness and the nonround limit shape must be handled to recover the original, and prove their profile for that replacement. [Barbour–Reinert (2013), Theorem 3.2](https://arxiv.org/pdf/1202.5895#page=33) prove a quantitative profile for deterministic geodesic balls of general shape; their Theorem 3.4 gives an upper bound on the completion delay of order the \(1/d\) power of the logarithm. [Barbour–Röllin (2018)](https://arxiv.org/abs/1706.05483) refine prediction of the profile in a locally deterministic model. Below a common-clock coupling proves the original stochastic-lattice profile in the entire power window \(0<\alpha<3\) of Chatterjee–Durrett, as well as a wider range. A separate empty-cone argument gives the sharp completion delay and its order-one random shift, already new for the deterministic-ball model compared with these results. The endpoint \(\alpha=3\), the general unconstrained slowly vanishing contact rate, and the game-theoretic equilibrium are not addressed.

## 1. Statement

Fix \(d\ge2\). On \((\mathbb Z/N\mathbb Z)^d\), information from an informed site permanently informs each nearest neighbor at rate \(r>0\) (Aldous uses \(r=1/4\) in \(d=2\)). Independently it sends contacts at total rate \(\rho_N\) to uniform sites. Start from one site (fixed or uniform), let \(F_N(t)\) be the informed fraction, and let \(T_N\) be the first time all sites are informed. A negative argument of \(F_N\) means zero. Identical results hold when long contacts exclude the source and its nearest neighbors, either keeping the per-pair rate \(\rho_N/N^d\) or normalizing the total rate to \(\rho_N\).

Let \(q\) be the usual rate-\(r\) undirected exponential first-passage norm on \(\mathbb Z^d\), \(A\) the volume of its unit ball, and write
\[
 \lambda_N=(d!\rho_N A)^{1/(d+1)},\qquad a_N=\lambda_N^{-1},
 \qquad \Lambda_N=N^d\lambda_N^d/A,\qquad c_d=d!/(d+1).
\]
Assume
\[
             \Lambda_N\longrightarrow\infty,\qquad
             a_N/(\log N)^{12}\longrightarrow\infty.                 \tag{1}
\]
In particular \(\rho_N=N^{-\alpha}\) with \(0<\alpha<d+1\) works.

Let \(W>0\) be the mean-one Barbour–Reinert branching limit for their gossip process in dimension \(d\), based on one ancestor, equivalently the branching process whose age-dependent offspring Poisson intensity is \(s^d/d!\) in rescaled time. Define
\[
 h(x)=1-\mathbb E\exp(-e^xW),\qquad
 m_h=\int_0^\infty (1-h(y))\,dy-\int_{-\infty}^0 h(y)\,dy,
 \qquad b_N=((d+1)!\log\Lambda_N)^{1/(d+1)}.
\]
Let \(z_N=h^{-1}(1-\Lambda_N^{-1})\) and \(e_N=(\log\log\Lambda_N)/b_N^d\) for sufficiently large \(N\). There is a joint realization with a real \(U_N\) distributed as \(\log(c_dW)\), for every \(N\), on which
\[
 \begin{split}
 \sup_{x\in\mathbb R}
  \left|F_N\big(a_N(\log\Lambda_N+x)\big)-h(x+U_N)\right|&=o_{\mathbb P}(1),\\
 \lambda_N T_N-\log\Lambda_N&=z_N-U_N+O_{\mathbb P}(e_N),               \tag{2}\\
 z_N&=b_N+m_h+O(1/b_N).
 \end{split}
\]
Thus the same single random shift governs the whole macroscopic profile and the completion time after subtracting its explicit extra delay. A fixed-level hitting time \(T_{N,p}=\inf\{t:F_N(t)\ge p\}\), \(0<p<1\), also satisfies
\[
   \lambda_N(T_N-T_{N,p})=z_N-h^{-1}(p)+O_{\mathbb P}(e_N).
\]
In \(d=2\) the extra leading delay on the \(\lambda_N\)-clock is \((6\log\Lambda_N)^{1/3}\), not a square-root logarithm. The shrinking error in (2) is not an assertion of a further limiting extreme-value law. For Aldous's integral equation with coefficient 1 rather than \(1/2\), the deterministic curve in \(d=2\) is \(F_1(s)=h(2^{1/3}s)\), as the change of variables in (7) below shows.

## 2. Coupling lattice and deterministic growth point by point

Use the quotient norm metric, also called \(q\), on the continuous torus \(\mathcal T_N=(\mathbb R/N\mathbb Z)^d\) with Lebesgue volume \(N^d\). Partition it into unit half-open cubes \(C_v\) centered at lattice points (use the corresponding closed cubes for touch/full times). Let \(D\) bound the norm diameters of the cells. In the continuum model each germ, beginning with the origin at time zero, grows a closed \(q\)-ball whose radius equals its age. Germs are added at rate \(\rho_N\) times covered volume, at uniform independent locations given the past. Allow germs even at already covered locations; they add nothing to future balls by the triangle inequality. This is the deterministic-geodesic-ball gossip model, not an assumption about the actual local growth on the lattice.

For each ordered pair of cells \((v,w)\), take a Poisson clock of rate \(\rho_N/N^d\) in operational time, and independent uniform destination marks in \(C_w\). Its operational time at physical time \(t\) is
\[
                  I_v(t)=\int_0^t |C_v\cap Y_s|\,ds,
\]
where \(Y_s\) is the union of balls already planted. The construction is inductive over physical births: until the next threshold is hit the ball geometry is deterministic, and the next operational threshold in each clock is exponential after its revealed elapsed time. The total rate is bounded by \(\rho_N N^d\), so there is no explosion. The conditional rate for \((v,w)\) is \((\rho_N/N^d)|C_v\cap Y_t|\); summing proves precisely the continuum model above. All first operational thresholds \(E_{vw}\) are independent exponentials of rate \(\rho_N/N^d\).

Write \(\tau_v^o,\tau_v^f\) for first touch and first full cover of the closed cube. The first physical birth \(J_{vw}\) of the \((v,w)\) clock obeys
\[
                    \tau_v^o+E_{vw}\le J_{vw}\le \tau_v^f+E_{vw}.     \tag{3}
\]
Indeed \( (t-\tau_v^f)_+\le I_v(t)\le(t-\tau_v^o)_+\). Overlaps of closed cells are null for the volume and the destination marks.

Use a directed two-layer graph: a local arc from a seed state at \(v\) to a contact state at \(w\) has prescribed local cost \(M(v,w)\), and a long arc from contact state \(v\) to seed state \(w\) has cost \(E_{vw}\). Start at the origin seed. The two layers prevent chaining the artificially cheap local costs without intervening long arcs. For \(M_\pm(v,w)=(q(v,w)-2D)_+\) and \(q(v,w)+2D\), respectively, let \(t_v^\pm\) be shortest arrival times at the contact states. Pathwise,
\[
                     t_v^-\le\tau_v^o\le\tau_v^f\le t_v^+.           \tag{4}
\]
For the first inequality induct over actual continuum germs: the source cell of each contact was touched by a previous germ (its first birth delay is strictly positive in (3)), its center-to-center local cost in the minus graph is no larger than the time the earlier germ needed to touch it, and every birth from a row to the same destination cell is no earlier than the first one. This reaches the new germ's seed state by its actual time. Applying the same local bound to the germ responsible for first touch yields the inequality. For the last inequality follow any plus graph path. A germ somewhere in its current seed cell by the prescribed deadline guarantees full cover of the next cell within the plus local cost. By (3), a first birth to the following seed cell then exists by the prescribed deadline; if that birth already occurred, it still supplies the needed germ. Induct along the path.

In the actual lattice take the local cost \(T_{\mathrm{nn}}(v,w)\) from an independent rate-\(r\) undirected exponential nearest-neighbor edge environment. The resulting two-layer contact arrival \(t_v^\ell\) has the true lattice law. To see the memoryless correspondence, at the first reached endpoint of each unordered near edge its unexposed exponential may be revealed; the opposite endpoint, if it is still unreached when that delay expires, is then reached. Analogously the first useful clock of each ordered long pair starts when its source is first reached. Revealing the respective unused variables this way gives the stated rates even when other paths reach the target first. The ordinary static shortest paths on the union of near and long edges are exactly the two-layer paths minimized over the intermediate local portions. Adjacent pairs having both kinds of clock cause no issue.

We prove the comparison of the three local costs uniformly on the relevant horizon
\[
                   H=4a_N\log\Lambda_N=o(N).
\]
The last relation follows from \(N/a_N=(A\Lambda_N)^{1/d}\). Let \(h_N=C H^{3/4}\) for a sufficiently large fixed \(C\). With probability \(1-o(1)\), simultaneously at all lattice pairs for which \(T_{\mathrm{nn}}(v,w)\le H\) or \(q(v,w)\le2H\),
\[
                           |T_{\mathrm{nn}}(v,w)-q(v,w)|\le h_N.     \tag{5}
\]
Here are the details of torus transfer. On \(\mathbb Z^d\), [Kesten 1993, §1](https://doi.org/10.1214/aoap/1177005426) gives exponential concentration on scale \(\sqrt{|v-w|}\) about the mean, and [Alexander 1997, Theorem 3.2](https://doi.org/10.1214/aop/1024404277) gives mean bias \(O(\sqrt{|v-w|}\log(2+|v-w|))\), both uniform over lattice displacement (see also their combination as (2.3)–(2.4) in [Amir–Elboim–Kozma, §2](https://arxiv.org/pdf/2611.30382#page=5)). For large \(R=|v-w|_1\) this gives \(\mathbb P(|T_{\mathbb Z^d}(v,w)-q(w-v)|>R^{3/4})\le C'e^{-c R^{1/4}}\). Around each \(v\), embed the torus edges in a box of radius \(K H+2\) around a lift of \(v\) into an iid infinite lattice (fill unused edges arbitrarily independently). For fixed large \(K\), no simple path of length \(\lfloor K H\rfloor\) from any such origin in the torus or in its completion has total cost at most \(3H\), except with probability \(O(N^d e^{-cH})\): use the exponential lower Chernoff bound and the count \((2d)^{\lfloor KH\rfloor}\). The boxes inject for large \(N\), so the completions are legitimate and need not be independent across origins. Union-bound the displacement tail over all pairs with \(H^{1/2}\le R\le KH+2\); the result is \(o(1)\) since \(H^{1/8}/\log N\to\infty\). For \(R<H^{1/2}\), a coordinate path costs at most \(O(H^{1/2}\log N)=o(H^{3/4})\) by the maximum torus edge bound. Whenever \(q(v,w)\le2H\), its norm-minimizing lift has \(\ell^1\)-size \(O(H)\) and is unique among such lifts. The comparison gives an infinite-lattice route of cost at most \(3H\), confined to the box, so it projects to the torus. Conversely a torus path of cost at most \(3H\) lifts in the box (and its endpoint is the unique lift there for large \(N\)); its cost bounds the infinite-lattice minimum from above. When \(T_{\rm nn}\le H\), use this latter observation first and then project its infinite-lattice comparison geodesic, whose time is at most \(H\). This proves (5).

There cannot be many long arcs on fast paths. On (5), all local segments of time at most \(H\) in any of the three graphs are bounded below by the deterministic cost \(\widetilde M(v,w)=(q(v,w)-h_N-2D)_+\). Each minimizing path can be taken simple in the two-layer graph and hence uses distinct long arcs. For \(s=L/a_N\) with fixed sufficiently large \(L\), the expected sum of \(e^{-s\,\mathrm{cost}}\) over prefixes with \(k\) distinct long arcs starting at the origin seed, using only \(\widetilde M\) as local cost, is at most
\[
 \left(\frac{\rho_N}{s}\sup_v\sum_w e^{-s\widetilde M(v,w)}\right)^k
 \le \left(C'\frac{\rho_N}{s}
                     (s^{-d}+(h_N+2D+1)^d)\right)^k
 \le 2^{-k}.
\]
The first factor uses independent distinct \(E_{vw}\) and \(\mathbb E(e^{-sE_{vw}})\le\rho_N/(N^ds)\); the sum over long destinations supplies \(N^d\). Dropping distinctness only in the resulting deterministic sum is valid. For the spatial sum use the count \(O((1+R)^d)\) of representatives within norm radius \(R\), then unit intervals in scaled distance beyond the cutoff. The final inequality uses \(h_N=o(a_N)\) and \(\rho_N a_N^{d+1}=1/(d!A)\). Thus \(e^{sH}2^{-k}=o(1)\) for \(k=\lceil B\log\Lambda_N\rceil\) with \(B\) large. A path of time at most \(H\) with \(k\) or more long arcs has such a prefix, regardless of how its endpoint was chosen. In particular every minimizing path of time at most \(H\) in any graph can be taken with fewer than \(k\) long arcs on an event of probability \(1-o(1)\).

In every minimizing path of time at most \(H\), each local piece obeys (5), either because it is a true short passage of cost at most \(H\) or because its deterministic local cost bounds \(q\) by \(H+2D\). Replacing all its local pieces by either of the other local costs changes its total time by at most
\[
        \eta_N=(k+1)(h_N+2D),\qquad
        \lambda_N\eta_N=O(a_N^{-1/4}(\log\Lambda_N)^{7/4})
                         =o(1/\log\Lambda_N).                       \tag{6}
\]
Section 3 proves that the continuum is already fully covered by \(H/2\), with probability \(1-o(1)\). Then (4) makes every minus arrival at most \(H/2\). Comparison along each minus path puts the plus and lattice arrivals below \(H\) as well, so the comparison applies in both directions. Consequently on the same event every point in \(C_v\) has continuum arrival within \(\eta_N\) of \(t_v^\ell\), simultaneously for all \(v\). In particular the two completion times differ by at most \(\eta_N\), and their fraction curves are bounded by one another shifted by \(\eta_N\) in time.

For original variants with excluded nearby contacts, couple their physical lattice Poisson streams and the inclusive model's streams by adding/deleting the differing rates. The total rate of modified attempts, even counting all possible sources regardless of whether informed, is \(O(\rho_N)\) (there are \(2d+1\) forbidden destinations per source and the remaining relative rate correction is \(O(N^{-d})\)). Therefore the process changes on \([0,H]\) with probability at most \(O(\rho_N H)=o(1)\). Couplings in separate equivalent realizations can be joined conditional on the common particle or germ trajectory; these trajectories are standard Borel objects, encoded by their finite-time lists of events.

## 3. Sharp completion in the continuum

The norm torus is geodesic for \(q\) and is a homogeneous flat torus for its volume. For \(s\) below a constant times \(N\), a \(q\)-ball has volume exactly \(A s^d\); for other \(s\), its volume is at most \(A s^d\) by projection. Hence Barbour–Reinert's condition (2.36) holds with constants uniform in \(N\); its growth metric is allowed to be different from the Riemannian volume metric (their §1 explicitly allows rectangular neighborhoods on the torus). In their notation \(L=N^d\), \(v(K)=A\), \(\lambda_0=\lambda_N\), \(\Lambda=\Lambda_N\), and \(C_d=c_d\). For example, equivalently rescale space and time by \(\lambda_N\) to use a fixed contact intensity and torus volume \(A\Lambda_N\to\infty\). In centered scaled time \(x=\lambda_N t-\log\Lambda_N\), their Theorem 3.2 gives, on an augmented space, \(U_N\overset{d}=\log(c_d W)\) and
\[
        \sup_x|\widetilde F_N(x)-h(x+U_N)|\le\varepsilon_N
\]
with probability \(1-o(1)\), where \(\widetilde F_N\) is the continuum covered fraction and \(\varepsilon_N\) is bounded by a fixed negative power of \(\Lambda_N\). The left tail \(h(x)\le e^x\) follows from \(\mathbb EW=1\); the right tail \(1-h(x)\) is integrable against every power of \(x\) by their (2.34), or by their proof of Theorem 3.2. Also \(h\) is strictly increasing with \(0<h'(x)\le 1/e\). Their (2.33) states precisely
\[
             J(x):=-\log(1-h(x))
              =\frac1{d!}\int_{-\infty}^x (x-y)^d h(y)\,dy.           \tag{7}
\]

Now realize the same continuum model by independent Poisson potential destinations in physical space-time with intensity \(\rho_N\,dz\,dt\) and uniform marks on \([0,1]\). Keep a potential destination just when its mark is at most the pre-event covered fraction. This has the correct conditional rate and independent uniform destination (including redundant germs). If necessary extend this realization by the conditional law supplying the Barbour–Reinert variable \(U_N\); no independence from that variable is asserted or used. On \(\{|U_N|\le M\}\) split \([-M,M]\) into deterministic intervals \([u_j,u_{j+1}]\) of length at most \(1/\log\Lambda_N\). For each interval, form two deterministic probability thinnings of the same potential Poisson process with retention curves on the \(x\)-clock
\[
                p_j^-(x)=(h(x+u_j)-\varepsilon_N)_+,\qquad
                p_j^+(x)=\min(1,h(x+u_{j+1})+\varepsilon_N).
\]
On the profile event and when \(U_N\) is in this interval, the actual germ set contains the first thinned set and is contained in the second. **Probability estimates for each deterministic thinning below are unconditional**, and then union-bounded over \(O_M(\log\Lambda_N)\) intervals.

In the rescaled space torus, the backward cone of a point at time \(x\) consists of potential birth times \(y\in[-\log\Lambda_N,x]\) and possible centers at distance at most \(x-y\). All times used below have \(x=O((\log\Lambda_N)^{1/(d+1)})\), so all cone cross sections are genuine \(q\)-balls of volume \(A(x-y)^d\) in rescaled space (the largest radius is \(O(\log\Lambda_N)=o(\lambda_N N)\)). For either deterministic thinning, its number of retained points in a cone is Poisson with mean
\[
       \frac1{d!}\int_{-\log\Lambda_N}^x (x-y)^d p_j^\pm(y)\,dy
           =J(x+u)+o(1),                                            \tag{8}
\]
where \(u=u_j\) or \(u_{j+1}\) respectively, uniformly for bounded \(M\) and these times. This uses \(\rho_N\lambda_N^{-(d+1)}A=1/d!\), the missing left tail bounded by \(O_M(\Lambda_N^{-1}(\log\Lambda_N)^d)\), and thinning error \(O(\varepsilon_N(\log\Lambda_N)^{d+1})\).

Take a fixed \(K>d+3\), and let \(z_N^\pm=J^{-1}(\log\Lambda_N\pm K\log\log\Lambda_N)\). For bin \(j\) use the lower thinning at time \(x=z_N^+-u_j\). A grid of \(O(\Lambda_N(\log\Lambda_N)^d)\) points with covering radius at most \(1/\log\Lambda_N\) exists in the rescaled norm torus. By (8) the probability any grid point has empty cone is at most \(O((\log\Lambda_N)^{d-K})\). Once all grid points are reached, their responsible balls cover the entire torus after an additional \(1/\log\Lambda_N\) by the triangle inequality; we need not use the initial ball in this upper estimate.

For the other direction use the upper thinning at time \(x=z_N^--u_{j+1}\). Choose at least \(c\Lambda_N/(\log\Lambda_N)^d\) deterministic points with mutual distance greater than three times the maximal cone radius and all outside the initial ball at the deadline. Existence follows, for example, by maximal packing and the torus ball-volume bound, discarding the bounded number of separated centers near the initial ball. The cones are pairwise disjoint, hence their emptiness events independent. Each is empty with probability \((1+o(1))\Lambda_N^{-1}(\log\Lambda_N)^K\) by (8). Thus the probability no tested point is vacant is at most \(\exp[-c'(\log\Lambda_N)^{K-d}]\). These absolute bounds continue to go to zero after the union over intervals. Bound \(U_N\) first at any fixed \(M\), then send \(M\) to infinity using its fixed distribution. The continuum completion \(x_{\rm end}\) satisfies
\[
 z_N^- - U_N -1/\log\Lambda_N
          \le x_{\rm end}
          \le z_N^+-U_N+2/\log\Lambda_N
\]
with probability tending to one. In particular it precedes \(H/2\) in physical time with this probability.

For large positive \(x\), shift the integral in (7) relative to \(1_{\{y>0\}}\) and use the finite moments of the two tails:
\[
    J(x)=\frac{x^{d+1}}{(d+1)!}-m_h\frac{x^d}{d!}+O(x^{d-1}),
        \qquad J'(x)\sim x^d/d!.
\]
This gives \(z_N^\pm-z_N=O(e_N)\) and \(z_N=b_N+m_h+O(1/b_N)\). This proves the continuum version of (2). In the lattice coupling, (6) is smaller than \(e_N\), and the \(1/e\)-Lipschitz bound on \(h\) converts the pathwise time shift of the fraction curves into an error at most \(\varepsilon_N+\lambda_N\eta_N/e=o(e_N)\), on a probability \(1-o(1)\) event. Finally \(h'(h^{-1}(p))>0\) gives the fixed-level version by bracketing its first crossing. No quantitative smoothness, curvature, or explicit formula of the exponential limit shape is needed.
