# First-order two-snapshot Palm genealogy in the actual transient lattice model

Consider Aldous's Model 1 from [the 2012 low-density genealogy problem](https://www.stat.berkeley.edu/~aldous/Research/OP/cbrw.html): symmetric rate-one nearest-neighbor random walk on \(\mathbb Z^d\), a birth on a uniformly chosen neighboring site at rate \(\beta\) per occupied site, and instantaneous coalescence. Take the stationary product law of density \(p_\beta=\beta/(1+\beta)\). We allow either of two precise conventions: (i) a birth arrow into an already occupied site records a newborn instantaneous coalescence and hence an ancestral arrow, or (ii) an attempted birth into an occupied site is omitted from the genealogy. The physical configurations are the same.

Let \(h\in(0,1]\), \(t=h/\beta\), and take the rooted bipartite **incidence graph between times \(0,t\)**, with edges given by ancestry and no spatial positions. For earlier-time Palm sampling, let \(P_{\beta,h}^{-}(1{:}1),P_{\beta,h}^{-}(1{:}2),P_{\beta,h}^{-}(2{:}1)\) be the probabilities that the component of the root is precisely the indicated entire connected component (one edge, or a star with one vertex on one side and two on the other). For \(d\ge3\), let
\[
 \gamma=\mathbb P(\text{two independent rate-one walks begun at neighboring sites never meet})>0.
\]
Then, with errors understood as \(\limsup_{\beta\downarrow0}|\mathrm{error}|\le C_d h^2\),
\[
 \big(P^-_{\beta,h}(1{:}1),P^-_{\beta,h}(1{:}2),P^-_{\beta,h}(2{:}1)\big)
   =(1-3\gamma h,\ \gamma h,\ 2\gamma h)+O(h^2).
 \tag{1}
\]
For later-time Palm sampling the same statement holds with \(1{:}2\) and \(2{:}1\) interchanged. The sum of all other cases is at most \(C_d h^2\) in the \(\limsup\). Order of limits: first \(\beta\downarrow0\) at fixed \(h\), then \(h\downarrow0\). We neither assert exact convergence at fixed \(h\) for every mixed-incidence event nor identify the full process limit. The one-sided Yule limit is prior; the quantitative mixed-incidence control and four resulting Palm rates are the additional result. They complement the purely structural Palm obstruction to Aldous's time-stationary distinguished-line proposal.

## 1. Graphical conventions, reversibility, and the known one-sided limit

For each oriented neighbor pair \(x,y\), use a jump arrow of rate \(1/(2d)\) and a birth arrow of rate \(\beta/(2d)\), independently. A jump from \(x\in S\) removes \(x\) from the occupied set \(S\) and adjoins \(y\); a birth from \(x\in S\) adjoins \(y\) leaving \(x\). In the additive genealogy (i), use the corresponding arrow along with persistence of the other particles, including the birth arrow into a previously occupied \(y\). Both set maps preserve unions. Therefore the forward descendant set of one occupied root is exactly the process from that singleton with the same arrows, independent of the whole initial occupation configuration (conditional on root occupied). This autonomy is used only for the additive genealogy. All empty-source proposals can be ignored.

The marked occupied-event process is reversible under product density \(p_\beta\), reversing arrows: a jump into empty space reverses its own direction, and a birth into a vacant site reverses a coalescing jump of the new site into the continuing parent. These two inverse transitions have rates in ratio \(\beta:1\), exactly compensated by Bernoulli product probabilities; each ordered edge can be matched separately even when several transitions give the same new configuration. A birth arrow into an occupied site leaves the occupation unchanged and, when included, reverses to the equally rated birth arrow in the opposite direction between occupied sites. Thus (i) and (ii) are both reversible as **marked genealogies**. One can verify equality of marked path probabilities on a finite torus by the usual detailed-balance telescoping including these null moves, then exhaust by tori for bounded time intervals. The local graphical construction permits this because the backward space-time dependency region of a finite collection of sites over any fixed physical horizon is almost surely finite (dominate it by branching finite-rate nearest-neighbor paths). The same exhaustion applies when exploring finitely many ancestor/descendant generations across the snapshots, since each single-cone count is finite on a bounded physical interval. In particular, the additive backward ancestor clone conditional on current full occupancy is, in law, the singleton process with fresh independent arrows. At the Palm site the other occupation indicators are independent Bernoulli \(p_\beta\).

For the one-sided cardinality at \(t=h/\beta\), the limit of the entire clone after snapshot pruning is already supplied by [Durrett–Zähle, *On the width of hybrid zones*, SPA 117 (2007), 1751–1763, Lemma 2.1 and its \(d\ge3\) proof](https://sites.math.duke.edu/~rtd/hz/dzMay19.pdf#page=6) (also [Durrett et al., *Spatial Moran models II*, Appendix G](https://pmc.ncbi.nlm.nih.gov/articles/PMC4947874/)). We need only the following self-contained first-order assertion, not that stronger theorem or its pruning convention. Starting from a singleton, the first birth proposal has independent rate-\(\beta\) exponential waiting time. Ignore all further proposals; this changes the cardinality event at \(t\) with probability at most that a pure rate-\(\beta\) Yule envelope has made at least two births by \(t\), which is \((1-e^{-h})^2=O(h^2)\). Given the first birth at \(u\le t\), the truncated clone has size two at \(t\) precisely if the two walks started at neighboring sites have not met by \(t-u\); write \(\phi(v)\) for their survival probability up to \(v\). Thus
\[
 \mathbb P(|D_x|=2)
 =\int_0^t\beta e^{-\beta u}\phi(t-u)\,du+O(h^2)
 =\beta\int_0^t\phi(v)\,dv+O(h^2)
 =\gamma h+O(h^2)+o_{\beta\downarrow0}(1)
\]
at fixed \(h>0\). The second equality has error at most \(\int_0^t\beta^2 u\,du=h^2/2\); the last uses \(\phi(v)\to\gamma\) and its Cesàro average.

For completeness, the same one-sided limit holds if ghost arrows into occupied sites are omitted. Compare the additive descendant clone of the earlier Palm particle with the clone using only successful birth arrows; the former contains the latter. A difference requires some occupied-target birth arrow out of the additive clone before time \(t\). At time \(u\), Palm mass transport across times \(0,u\) gives
\[
 \mathbb E_{\mathrm{Palm},0}
       \sum_{x\in D_u(0)} \frac{\#\{y\sim x:y\in S_u\}}{2d}
  =\mathbb E_{\mathrm{Palm},u}
       \left[|A_u(0)|\,\frac{\#\{y\sim 0:y\in S_u\}}{2d}\right]
  =p_\beta\,\mathbb E |A_u(0)|.
\]
The latter independence follows from the just-proved reversal and autonomous additive clone conditional on full current occupancy. Integrating the rate \(\beta\) and using \(\mathbb E |A_u(0)|\le e^{\beta u}\) bounds the ghost discrepancy probability by \(p_\beta(e^h-1)=O(\beta h)\) for \(h\le1\). Marked reversal gives the same for the backward clone. In both conventions each forward or backward clone is dominated in count by the additive clone, hence by the pure Yule envelope at rate \(\beta\). This also bounds the probability of size at least 3 and the expected size times that indicator by \(O(h^2)\), uniformly at \(t=h/\beta\).

## 2. Mixed-incidence bound using a sum of relative ranges

For an earlier root \(x\), write \(D_x\) for its later descendant set and \(A_y\) for the earlier ancestors of a later \(y\), in either chosen convention. The principal estimate is
\[
 \mathbb E_{\mathrm{Palm},0}
 \sum_{y\in D_x}
     \mathbf 1_{\{|D_x|\ge2,\ |A_y|\ge2\}}
      \ \le\ C(h^2+\beta h)
      \qquad(0<h,\beta\le1).
 \tag{2}
\]
If \(y\) is counted, some other occupied source \(z\ne x\) has also reached \(y\); in particular the **additive** clones of \(x,z\) intersect by time \(t\). Bound the left side by the additive size of \(D_x\) times its indicator of size at least two, times the total number of such occupied \(z\). In product Palm at \(x=0\), for each fixed \(z\ne0\) its occupation indicator has probability \(p_\beta\) independently of the additive clones (the latter only use graphical arrows). This permits summing over all locations.

Here is the explicit domination in this sum. Two additive singleton clones, until their first intersection, have the law of two independent coalescing branching walks stopped at their first intersection, because their occupied source sites are disjoint and only outgoing arrows at their respective sites act. The first clone can continue unchanged after the intersection in this coupling; to obtain the joint clone law, use the first clone's arrows at sources then common to both, and independent clocks at the second clone's other sources. Dominate each of the two independent walks by a pure branching random walk: keep all attempted newborns and let all particles independently walk and branch forever; the thinned coalescing clone uses the clocks of the surviving representatives and, at a meeting of two representatives, drops one of them. Thus the first clone's full count up to time \(t\) is bounded by its pure tree, and intersection of the two clones before \(t\) implies intersection of the two independent pure trees (which are used up to the first intersection). This construction can be performed separately for each \(z\); a simultaneous coupling for all \(z\) is unnecessary.

Let \(\mathcal X,\mathcal Z\) be independent pure trees started at 0, with \(N_{\mathcal X},N_{\mathcal Z}\) the number of individuals born by \(t\) (all still alive), and \(J_{\mathcal X},J_{\mathcal Z}\) the total number of jumps of all their walker paths before \(t\). For a fixed realization of the pair, a pair of individuals \(i,j\) can meet after shifting \(\mathcal Z\) by \(z\) only at a shift in the range of their relative path during their overlapping lifetimes. This range has size at most one plus their two jump counts. Summing over all pairs and then all shifts,
\[
 \sum_{z\in\mathbb Z^d}
  \mathbf 1\{\mathcal X\text{ and }\mathcal Z+z
                 \text{ intersect by }t\}
 \ \le\
 N_{\mathcal X}N_{\mathcal Z}
   +J_{\mathcal X}N_{\mathcal Z}+N_{\mathcal X}J_{\mathcal Z}.
\]
Each shift has exactly the required pure-tree law. Multiply by \(p_\beta N_{\mathcal X}\mathbf 1_{\{N_{\mathcal X}\ge2\}}\), take expectation, and use the preceding domination. Both pure counts are geometric with mean \(e^h\), and
\(\mathbb E[N_{\mathcal X}^2\mathbf 1_{\{N_{\mathcal X}\ge2\}}]\le C h\) for \(h\le1\). Conditional on pure birth times and genealogy (which are independent of the motions), the jump total has mean at most \(t\) times the final count. Thus the expectation is at most \(C p_\beta (1+t)h \le C(\beta h+h^2)\). This proves (2) without conditioning on away-from-the-root occupancy at any intermediate time.

## 3. The four rates and the exceptional components

A later root of earlier ancestor count 2 is a pure two-to-one merger unless one of those ancestors has at least two later descendants. The exceptional probability is bounded by (2) using Palm mass transport on all offending incidences. Its size-2 probability is \(\gamma h+O(h^2)+o_{\beta\downarrow0}(1)\) by the one-sided limit. Therefore the later Palm pure-merger probability is \(\gamma h+O(h^2)+o(1)\); the earlier Palm pure-merger probability is twice that by exact double counting (each pure component has two earlier vertices and one later vertex, with equal total particle intensities at the two times). Marked reversal gives the symmetric pure-split rates.

For clarity the listed motifs exhaust the graph around an earlier root except with probability \(O(h^2+\beta h)\): if \(|D_x|\ge3\), use Yule domination; if \(|D_x|=2\) and either target has another ancestor, use (2); if \(|D_x|=1\) and its child has at least three ancestors, use Palm mass transport and \(\mathbb E[|A_y|\mathbf1_{\{|A_y|\ge3\}}]=O(h^2)\). Finally if \(|D_x|=1\), its child has exactly two ancestors, and the other ancestor has more than one descendant, count both earlier vertices by mass transport against twice the already bounded later exception. The only remaining cases are the three full connected components in (1). Subtracting their probabilities therefore gives the one-to-one term and completes the claim. Matching a candidate two-time law at first order requires these Palm asymmetries; the independent stationary-trunk model fails them, but higher-order dynamics are not established.
