# Exact volume-normalized limits for Euclidean graph spanners, with no Steiner vertices

Let \(d\ge2\) and \(s>1\). For a finite set \(P\subset\mathbb R^d\), let \(W_s(P)\) be the minimum sum of edge lengths of a graph with vertex set exactly \(P\) in which every \(x,y\in P\) have a path of length at most \(s|x-y|\). Geometric crossings do not permit changes of edge. Write \(Q_R=[0,R]^d\). There are finite constants \(\gamma_d(s)\) and \(w_d(s)\) such that:

1. If \(P_n\) consists of \(n\) uniform cities in \(Q_{n^{1/d}}\), then \(n^{-1}W_s(P_n)\to\gamma_d(s)\) almost surely and in \(L^1\). The same limit holds for the unit-intensity Poisson process restricted to those cubes. More generally, if the unscaled cities in the unit cube have any bounded Borel probability density \(f\), and all coordinates are dilated by \(n^{1/d}\), the limit is
\[
                 \gamma_d(s)\int_{[0,1]^d} f(x)^{\,1-1/d}\,dx .          \tag{1}
\]
The Poisson counterpart uses intensity \(f(x/R)\) on \(Q_R\) with \(R=n^{1/d}\). For every fixed \(s,f,\eta>0\), the probability of deviation by at least \(\eta\) is \(O_{s,f,\eta,d,B}(n^{-B})\) for every \(B<\infty\), for large enough \(n\). The almost-sure assertion therefore does not need any particular coupling of the rows. The function \(\gamma_d\) is continuous on \(1<s<\infty\).
2. The same \(\gamma_d(s)\) is the attained minimum of the expected edge length per unit volume over stationary random \(s\)-spanners of the unit-intensity Poisson process on \(\mathbb R^d\), with no other vertices.
3. For worst-case graph-only inputs the limit
\[
       w_d(s)=\lim_{n\to\infty}\frac1n
       \sup_{\substack{P\subset Q_{n^{1/d}}\\|P|=n}} W_s(P)              \tag{2}
\]
exists at each exact \(s>1\).

**Scope and priority.** [Aldous–Lando 2015, §§2–2.1](https://www.stat.berkeley.edu/~aldous/Papers/me142.pdf#page=4) prove planar thermodynamic limits and the stationary interpretation for networks that permit Steiner vertices. Their finite-volume argument adds boundary roads, which are not permitted here. Their §4 constructs ordinary graph networks as upper bounds for the Steiner functional. The small-\((s-1)\) mean exponent in every dimension is already the [matching midpoint graph upper](aldous-lando-poisson-all-d-midpoint-upper.md) and [Steiner lower](aldous-lando-poisson-sharp-exponent.md), whose statements explicitly stop at finite-volume liminf/limsup outside the original planar Steiner limit; related lower-bound antecedents include Rao–Smith's 1998 technical report, Theorem 56, and Frieze–Pegden for mandatory graph edges. The worst graph exponent is already [Tóth's Theorem 1](https://arxiv.org/abs/2206.14911v3), *European J. Combin.* 118 (2024), 103927. We use its fixed-stretch upper bound as an input. The contribution here is exact limit existence at fixed stretch in the ordinary graph convention, not a new exponent or a leading constant as \(s\downarrow1\). The search also found random-embedding spanner results for edge counts and underlying random graphs, not (1)–(2).

## 1. Patching long pairs through a sparse set of original cities

We use the following consequence of Tóth's fixed-stretch bound: a set of \(m\) points in a cube of side \(R\) has an ordinary graph \(\sigma\)-spanner of weight at most \(C_{d,\sigma}R m^{1-1/d}\) for each fixed \(\sigma>1\). The empty and one-point graphs have weight zero. In particular, if at most one point is chosen per box of an order-\(a\) rectangular partition with \(O_d((R/a)^d)\) boxes, \(R\ge a\), the spanner on those chosen cities costs at most \(C_{d,\sigma} R^d a^{1-d}\).

Fix \(1<\sigma<s\), \(a\ge1\), and choose \(L\ge\sqrt d\,a\) with
\[
                  2(s+\sigma)\sqrt d\,a\le(s-\sigma)L .                \tag{3}
\]
In each occupied box of a refinement of mesh at most \(a\), mark one of its original cities. Suppose that a candidate graph already provides the claimed \(s\)-routes for all pairs at distance at most \(L\). Then each city connects to its box's marked city at cost at most \(s\sqrt d\,a\). Add the \(\sigma\)-spanner on the marked cities. A long pair at distance \(r>L\) has a route of length at most \(\sigma r+2(s+\sigma)\sqrt d\,a\le sr\). This only uses short routes already provided and the new graph on marked cities. There is no relaxation of the target stretch.

Partition \(Q_R\) into cells of a fixed cubical grid of step \(\ell\ge a\), intersected with \(Q_R\) (use half-open cells to assign boundary points); assume \(R\ge\ell\). Each cell is further partitioned along the coordinates into boxes of side at most \(a\), with at most \((\ell/a+1)^d\) boxes. There are at most \((R/\ell+1)^d\) cells, hence \(O_d((R/a)^d)\) marked cities globally. Also a separate \(\sigma\)-spanner on the marked cities of each cell has **combined** weight at most \(C_{d,\sigma}R^d a^{1-d}\), by the bound in a cube of side \(\ell\) for each cell.

Let \(S_{R,\ell}(P)=\sum_C W_s(P\cap C)\), with \(C\) running through these cells. Let \(D_{R,\ell,L}(P)\) be the sum of lengths of all pairs of cities of distance at most \(L\) with an endpoint within distance \(sL\) of an internal partition hyperplane. Then deterministically
\[
     |W_s(P)-S_{R,\ell}(P)|\le C_{d,\sigma}R^d a^{1-d}
                                      +D_{R,\ell,L}(P).               \tag{4}
\]
For the upper bound, take the local optimal graphs. A short pair that straddles cells is in \(D\) and can be added directly. Patch the long pairs globally as above. Conversely restrict a global optimal graph to edges with both endpoints in each cell. A short pair in a cell with an endpoint farther than \(sL\) from all internal hyperplanes has a global short route that stays in that cell: every point of the route is within distance \(sL\) of its start. Add the remaining short pairs in each cell directly, and patch long pairs separately there. Each retained global edge appears in at most one cell, and all paid short edges in the repair are in \(D\). This proves (4), including rectangular partial cells. Both comparisons use only original cities. For \(s\) in a compact subinterval of \((1,\infty)\), \(\sigma,L/a\) and the constants in (4) can be selected uniformly.

## 2. Convergence, density scaling, and concentration

Let \(\Pi_R\) be the Poisson process in \(Q_R\) with intensity \(f(x/R)\), where \(0\le f\le M\) and \(\int f=1\). There are \(O_d(R/\ell)\) internal planes in each coordinate direction. Their \(sL\)-neighborhood in \(Q_R\) has volume \(O_{d,s,L}(R^d/\ell)\). The second factorial moment measure is bounded by \(M^2\,dx\,dy\); integrating the second endpoint within distance \(L\) proves
\[
              \mathbb E D_{R,\ell,L}/R^d \ \le C_{d,s,L,M}/\ell.       \tag{5}
\]
For homogeneous intensity \(\rho\ge0\), put \(q_\ell(s,\rho)=\ell^{-d}\mathbb E W_s(\Pi_\rho\cap Q_\ell)\), and let \(q_\ell(s)=q_\ell(s,1)\). First take \(f=1\). The full cell contribution to \(\mathbb E S_{R,\ell}/R^d\) tends to \(q_\ell(s)\) as \(R\to\infty\); the \(O_{d,\ell}(R^{d-1})\) partial cells have bounded expected weight each (the complete graph suffices). Equations (4)–(5) give
\[
 \limsup_{R\to\infty}\left|R^{-d}\mathbb E W_s(\Pi_R)-q_\ell(s)\right|
                  \le C_{d,s} a^{1-d}+C_{d,s,L}/\ell .                \tag{6}
\]
The means are uniformly bounded by Tóth's bound and Jensen's inequality for the Poisson count to power \(1-1/d\). Given arbitrary accuracy, take \(a\) large, then \(\ell\) large. The gap between their limsup and liminf is at most twice the right side, so they have a common limit \(\gamma_d(s)\). The constants are uniform on compact stretch intervals. For every fixed \(\ell\), \(q_\ell(s)\) is continuous for \(s>1\): at a fixed \(s>1\) a candidate graph can change feasibility only when some simple route has length exactly \(s\) times the endpoint distance. Routes with an intermediate vertex have probability zero of this equality, since conditionally on the other vertex locations the sum of the two neighboring distances at this vertex has ellipsoidal level sets (possibly degenerate, still null for \(d\ge2\)). Direct edges have ratio one. The finite list of graphs and routes and the complete-graph weight bound give dominated convergence. Thus (6) also proves continuity of \(\gamma_d\).

For general bounded \(f\), let \(\rho_C\) be the average intensity on cell \(C\). On rescaling to the unit cube, the piecewise averages converge to \(f\) in \(L^1\): this is uniform for continuous functions since the cell diameters tend to zero, and conditional averaging contracts \(L^1\). A cell process can be coupled to intensity \(\rho_C\) there by sharing the pointwise minimum intensity. The probability of a discrepancy is at most \(\int_C |f(x/R)-\rho_C|\,dx\). By Cauchy–Schwarz and the uniform second moment of complete-graph weights on a fixed-size cell, the expected local weight error is bounded by a fixed constant times the square root of that probability bound. Sum over cells and apply Cauchy–Schwarz again; divided by \(R^d\) the aggregate error tends to zero. The same local coupling gives continuity of \(q_\ell(s,\rho)\) in \(\rho\) on bounded intervals. Ignoring the negligible partial cells as before, we obtain
\[
              R^{-d}\mathbb E S_{R,\ell}(\Pi_R)
                   \longrightarrow \int_{[0,1]^d}q_\ell(s,f(x))\,dx.
\]
For \(\rho>0\), real scaling gives exactly \(q_\ell(s,\rho)=\rho^{\,1-1/d}q_{\rho^{1/d}\ell}(s,1)\). For \(\rho=0\) the weight is zero. Tóth's bound and Jensen give \(q_\ell(s,\rho)\le C_{d,s}\rho^{1-1/d}\). Dominated convergence as \(\ell\to\infty\), followed by (4)–(5) with \(a\) arbitrarily large, gives the mean limit (1).

Here is a summable version of the argument. For fixed \(a,L,\ell\), the summands of \(S_{R,\ell}\) are independent under the Poisson law and each is bounded by a constant times the square of its cell count. The latter is Poisson with mean bounded uniformly in \(R\). Truncate at count \(\log R\) (replace the summand by zero above the cutoff). The probability of any truncation among \(O(R^d)\) cells, and the per-cell expectation cost, are \(O_A(R^{-A})\) for every \(A\). Applying Hoeffding to the independent truncated variables, bounded by \(C(\log R)^2\), gives deviation probabilities \(O_A(R^{-A})\) for deviations of any fixed positive multiple of \(R^d\).

For the error \(D\), put a unit coordinate grid on \(Q_R\). If a pair contributes to \(D\), both endpoint cells are within distance \(sL+L+2\sqrt d\) of a partition plane, and their grid indices differ by a bounded amount depending on \(L,d\). With \(N_J\) the count in unit cell \(J\), the inequality \(2N_JN_{J'}\le N_J^2+N_{J'}^2\) therefore bounds \(D\) by \(C_{d,L}\sum_{J\in\mathcal I}N_J^2\) for a deterministic set \(\mathcal I\) of at most \(C_{d,s,L}R^d/\ell\) cells. These counts are independent and have means at most \(M\). Truncation and Hoeffding show this upper bound exceeds \(C_{d,s,L,M}R^d/\ell+\eta R^d\) with probability \(O_A(R^{-A})\) for each fixed \(\eta>0\). For a target deviation first take \(a\) large and then \(\ell\) large so that these approximation errors and the limiting local-mean error are small. Equation (4) proves the stated deviation bound for Poisson rows.

For \(R^d=n\), conditioning the Poisson input on exactly \(n\) cities is precisely the fixed-count model, with the same deterministic approximation and target. The conditioning probability is of order \(n^{-1/2}\); paying its reciprocal preserves every polynomial decay rate. Borel–Cantelli gives almost-sure convergence. In the fixed-count model \(W_s/R^d\) is uniformly bounded by Tóth's estimate; in the Poisson model that estimate bounds it by \(C_{d,s}(N/R^d)^{1-1/d}\), with uniformly bounded second moments. This gives \(L^1\) convergence in both models.

## 3. Stationary variational identity and attainment

For a stationary random graph on Poisson cities, define its intensity \(\rho_G\) by placing the weight \(|x-y|\) of each edge at its midpoint: the expected resulting measure, if locally finite, is \(\rho_G\) times Lebesgue measure. This is equivalent to spreading each edge's weight as length along its segment by stationarity and the mass-transport identity. Infinite intensity does not affect the minimum.

For any stationary \(s\)-spanner of finite intensity, restrict to endpoints in \(Q_R\). Add direct short pairs within distance \(sL\) of the cube boundary by the same restriction argument as in (4), and patch long pairs through marked cities with cost \(C_{d,s}R^d a^{1-d}\). Internal retained edges have midpoint in the cube, so their expected weight is at most \(\rho_G R^d\). The expected boundary pair cost is \(O_{d,s,L}(R^{d-1})\) by the Poisson second factorial measure; the graph law itself need not be independent of anything. Let \(R\to\infty\) and then \(a\to\infty\) to obtain \(\gamma_d(s)\le \rho_G\).

For attainment, take measurably tie-broken optimal graphs of the unit Poisson input in \(Q_R\) and translate them by \(-U_R\) for an independent uniform \(U_R\in Q_R\). On any fixed bounded window, the vertex marginal tends to unit Poisson, and conditional on a bounded number of vertices the adjacency mark is a finite binary array. Diagonal local compactness therefore gives a subsequential joint law of locally finite vertices and edges: on nested cubes the consistency maps just discard the vertices outside the smaller cube and their incidences, and are continuous almost surely since Poisson has no boundary atoms or coincident points. The resulting law is stationary: shifting it through a fixed vector changes the prelimit law by at most the normalized symmetric difference of a cube with its translate. Its vertex law is unit Poisson. For two vertices in a fixed cube, all paths of length at most \(s\) times that cube's diameter stay in a fixed larger cube. Within this larger cube the existence of the short route is a closed condition on the finite adjacency array and coordinates; thus every pair in the limit has the required route, by a countable union of cube tests.

For a nonnegative continuous, compactly supported midpoint test \(\phi\), and with endpoints first restricted to a fixed bounded cube, the weighted sum is nonnegative and almost surely continuous under local convergence. In the finite model its mean is at most \(R^{-d}\mathbb E W_s(\Pi_R)\int\phi\): for each edge this follows by integrating the translated midpoint over \(U_R\). Portmanteau, followed by increasing the endpoint cutoff, bounds the limit expectation by \(\gamma_d(s)\int\phi\). Hence the stationary edge intensity is at most \(\gamma_d(s)\), and the reverse direction proves equality and attains the minimum.

## 4. The worst-case limit without intersection junctions

Let \(M_k=\sup_{|P|=k,P\subset Q_{k^{1/d}}}W_s(P)\), bounded by \(C_{d,s}k\). Fix \(a,L\) as in (3) and \(\ell=k^{1/d}\ge a\). Take a configuration of weight at least \(M_k-1\). In the large cube \(Q_R\), \(R=n^{1/d}\), tile as many complete cells of side \(\ell+2sL\) as fit in a Cartesian grid. In all but one place a copy of the configuration in the centered subcube of side \(\ell\); in the reserved cell place all leftover cities in its centered subcube, distinct. The required number \(n\) can be achieved since the copy count times \(k\) is at most \(n\). The occupied subcubes have mutual distance at least \(2sL\). Every short route for a pair of distance at most \(L\) from an original copy therefore uses exclusively cities of that copy. Restrict a global \(s\)-spanner to the copies, and patch their long demands separately by (3), at weight at most \(C_{d,s}\ell^d a^{1-d}\) each. The retained edges for different copies are disjoint, so
\[
      \liminf_{n\to\infty} M_n/n
         \ \ge\ \frac{M_k-1-C_{d,s} k a^{1-d}}{(\ell+2sL)^d}.
\]
Take \(k\to\infty\) along a subsequence realizing the limsup, with \(a,L\) fixed, then \(a\to\infty\). The liminf is at least the limsup. This proves (2) at the same target \(s\); no continuity of the worst-case function is used.
