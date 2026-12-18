# The travel metric of Aldous's dynamic Gabriel graph

Research manuscript. Independently checked internally; not externally refereed.

**Theorem.** In the planar space-time Poisson model of [Aldous, *Scale-invariant random spatial networks*, EJP 2014, §4.2, p. 22](https://www.maths.tcd.ie/EMIS/journals/EJP-ECP/article/download/2920/2920-16115-1-PB.pdf#page=22), assign speed \(s^{-\gamma}\) to edges born at time \(s\). Use the graph-path convention: roads can be entered or left at graph vertices, and retain every edge once born. The shortest travel times on the union of the native vertex sets admit a finite Euclidean-continuous extension to \(\mathbb R^2\times\mathbb R^2\) if and only if \(0\le\gamma<1/2\) (within \(\gamma\ge0\)). In that range the extension is a proper metric with the Euclidean topology and is locally Hölder of every exponent less than \(1-2\gamma\). Between any fixed two points its travel time has all finite moments. For \(\gamma=0\) the extended metric is exactly Euclidean almost surely, so this endpoint does not give a SIRSN; in fact its straight routes already have infinite local union length on any independent positive-intensity Poisson sample.

This proves the continuous-time-function assertion in the original construction, with the sharp range, and distinguishes its degenerate endpoint. Aldous explicitly includes \(\gamma=0\), proposes a continuous travel time for sufficiently small \(\gamma\), and separately asks for uniqueness of its optimizing route. **No positive-\(\gamma\) uniqueness, route compatibility, or SIRSN traffic-intensity claim is made here.** The same metric existence/threshold argument works if geometric intersections are allowed as turns, since its upper bounds use only graph edges and its lower bounds use only speeds on paths. The optimization conventions need not coincide.

Primary prior: [Aldous, arXiv:1204.0817, §4.2](https://arxiv.org/pdf/1204.0817#page=29), and [Aldous–Ganesan, PNAS 2013, §3](https://pmc.ncbi.nlm.nih.gov/articles/PMC3670310/) motivate the dynamic construction. [Howard–Newman, PTRF 1997, Thms. 1–2 and pp. 162–163](https://link.springer.com/content/pdf/10.1007/s004400050105.pdf#page=11) develop the static Euclidean first-passage optimization used as a local tool below, including the empty intermediate-point region condition for geodesic edges. We give the required local length bound directly. [Kendall](https://arxiv.org/abs/1403.1156) and [Kahn](https://arxiv.org/abs/1503.03976) concern the different speed-marked infinite-line construction. Targeted searches of this dynamic Gabriel formulation, its published §4.2, and the adjacent SIRSN literature found no exact result for its travel metric. This does not settle priority beyond those sources.

## 1. A static local route bound

For a unit-intensity Poisson process \(Q\) in the plane, consider all finite simple ordered paths in the complete graph on \(Q\). Write \(\ell(P)=\sum |e|\), \(E(P)=\sum |e|^2\). Fix \(a>0\) and choose \(b>0\) large enough that \(I=\int_{\mathbb R^2}e^{a|z|-b|z|^2}\,dz<1\). For any Borel \(W\) of finite area, Campbell's factorial formula gives
\[
 \mathbb E\sum_{\substack{P:\,p_0\in W\\P\text{ has }k\text{ edges}}}
             e^{a\ell(P)-bE(P)}=|W|I^k,\qquad k\ge1.
\]
Indeed, the integration variables are all the distinct path vertices, and the integrals over successive differences separate. Therefore, with \(\kappa=a/(2b)\),
\[
 \mathbb P\{\exists P:p_0\in W,\ \ell(P)\ge L,\ E(P)\le\kappa L\}
 \le C |W|e^{-aL/2}.
\tag{1}
\]
The quadratic-cost minimum for any two Poisson points is attained almost surely: work simultaneously in a countable exhaustion of \(W\)'s and integer bounds on \(E(P)\); (1) and Borel–Cantelli exclude unbounded Euclidean lengths for these paths. There are only finitely many vertices in the resulting bounded balls, and loops can always be removed. Every edge of a minimizing path is Gabriel: an intermediate point \(z\) in the open diameter disk of \(u,v\) has \(|u-z|^2+|z-v|^2<|u-v|^2\). Inserting it and removing any resulting loop improves the path. A.s. no Poisson triple has a right angle; this also holds simultaneously for all points of the time-marked process, by absolute continuity in finite space-time windows followed by exhaustion.

At any static age \(t\), the static Gabriel graph of \(Q_t\) is a subgraph of the retained dynamic graph, since a disk empty at age \(t\) was empty of older third points when its newer endpoint arrived. Thus the static quadratic geodesic yields a route, each of whose edge travel costs is at most \(t^\gamma\) times its Euclidean length. In particular any two native vertices are connected in finite time.

## 2. Simultaneous continuum extension

Let \(t_j=2^j\), \(\delta_j=t_j^{-1/2}\), and let \(q_j(x)\) denote a nearest point to \(x\) in \(Q_{t_j}\) (ties are immaterial). Fix a bounded disk \(K\). A deterministic \(\delta_j\)-grid covering \(K\) has \(O_K(2^j)\) sites. The Poisson void bound in balls of radius \(C\sqrt j\,\delta_j\), followed by the union bound and Borel–Cantelli, gives a.s. for all sufficiently large \(j\)
\[
 \sup_{x\in K}|q_j(x)-x|\le C'\sqrt j\,\delta_j.
\tag{2}
\]
After spatial rescaling by \(\sqrt{t_{j+1}}\), the age-\(t_{j+1}\) process has unit intensity. Each of the pairs \(q_j(x),q_{j+1}(x)\), and \(q_j(x),q_j(y)\) for \(x,y\in K\), \(|x-y|\le\delta_j\), then has direct quadratic cost at most \(C_0j\); their start lies in a deterministic disk of area \(O_K(2^j)\). Apply (1) with \(L=C_1j\), where \(C_1\) is large enough both for \(\kappa L\ge C_0j\) and for summability of the right side of (1). Hence a.s. eventually *all* these pairs have a quadratic minimizing Gabriel path of unscaled Euclidean length at most \(C_1j/\sqrt{t_{j+1}}\). Their dynamic travel times are bounded by
\[
 C_2 j\,2^{-j(1/2-\gamma)}=:b_j.
\tag{3}
\]
For \(\gamma<1/2\), \(\sum b_j<\infty\). The triangle inequality shows that the native distances \(d_\gamma(q_j(x),q_j(y))\) converge uniformly on \(K\times K\), since successive differences are bounded by \(2b_j\). If \(x\) is itself a native vertex, \(q_j(x)=x\) for all large \(j\). The limit therefore extends the graph travel metric and obeys, for every \(|x-y|\le2^{-j/2}\) and sufficiently large \(j\),
\[
 t_\gamma(x,y)\le b_j+2\sum_{k\ge j} b_k\le C_\gamma j\,2^{-j(1/2-\gamma)}.
\tag{4}
\]
Apply this on a countable disk exhaustion; it gives the claimed local Hölder property (also jointly via the triangle inequality) and uniqueness of the continuous extension. This construction needs no simultaneous no-tie assumption at random centers, since all nearest anchors in (2)–(3) satisfy the same bounds.

For moments, work between \(q_j(x)\) and \(q_{j+1}(x)\) at a fixed deterministic \(x\). In the age-\(t_{j+1}\) unit spatial scaling, both anchors have Gaussian distance tails from the rescaled \(x\), since the older cloud has intensity \(1/2\), the newer intensity \(1\). Independence is not needed. For any large \(L\), outside a probability \(O(e^{-cL})\), both anchors lie within \(c'\sqrt L\) of that center, with \(c'\) so small that the direct quadratic cost is at most \(\kappa L\). The start disk has area \(O(L)\); (1) shows that the rescaled length of a chosen minimizing quadratic path then exceeds \(L\) with probability at most \(O(L e^{-aL/2})\). Thus the anchor distance bound has \(L^p\)-norm \(O_p(t_{j+1}^{\gamma-1/2})\) for each fixed finite \(p\), uniformly in \(j,x\). At age one use the same argument between the two anchors of the specified fixed pair \(x,y\): \(|x-y|\) is fixed, so the bound holds for sufficiently large \(L\) with a threshold depending on it. Summing by Minkowski proves finite moments for \(t_\gamma(x,y)\).

## 3. Local lower bounds, properness, and the sharp obstruction

The expected number of retained roads born before \(s\) that intersect \(B_R\) satisfies
\[
 \mathbb E N_R(s)\le C(R^2s+R\sqrt s).
\tag{5}
\]
To see this, integrate the two endpoints by Mecke, writing \(u<t\) for the older mark and \(t\) for the newer mark, \(w\) for endpoint displacement and \(z\) for midpoint. The remaining Poisson process avoids the diameter disk up to time \(t\) with probability \(\exp(-\pi t|w|^2/4)\). Integrating \(0<u<t\) gives a factor \(t\). The set of midpoints for which the segment meets the ball has area \(\pi R^2+2R|w|\). Hence the integral is bounded by
\[
 \int_0^s\!\int_{\mathbb R^2}t(\pi R^2+2R|w|) e^{-\pi t|w|^2/4}\,dw\,dt,
\]
which is (5). This counts crossing roads with even both vertices outside \(B_R\).

In particular the roads intersecting any fixed compact disk have a.s. bounded maximum speed \(S\): there are only finitely many with birth mark at most 1, all strictly positive, and the others have speed at most 1. From \(x\) in a smaller disk with margin 1, a route to \(y\) either stays in the larger disk or pays the travel time of its first unit of displacement before exiting. This gives a lower bound \(S^{-1}\min(|x-y|,1)\) for graph travel time, and then for any finite continuous extension. It proves that the constructed extension is a genuine metric inducing the Euclidean topology, and that *any* finite continuous extension for the other \(\gamma\)'s could not collapse distinct points.

For properness when \(\gamma<1/2\), take \(R=2^k\), \(s_R=R^{-2-\eta}\) with \(\eta>0\) chosen so \((2+\eta)\gamma<1\). Equation (5) and Borel–Cantelli show that eventually no road of speed greater than \(R^{(2+\eta)\gamma}\) intersects \(B_R\). To go from any fixed compact to outside \(B_R\) consequently costs at least \((R/2)R^{-(2+\eta)\gamma}\) for all large \(R\). The same bound passes to the extension with, say, the target outside \(B_{2R}\). Thus metric-closed bounded sets are Euclidean-closed and bounded, hence compact in the common topology.

The space-time map \((x,s)\mapsto(cx,c^{-2}s)\) preserves Poisson intensity, and multiplies edge time by \(c^{1-2\gamma}\). Travel metrics are translation- and rotation-equivariant, and their continuous extension inherits all these laws from the unique extension on the native vertices. If \(\gamma\ge1/2\) and a finite continuous extension existed with positive probability, condition on the event of existence. This event is measurable (equivalently, for each compact disk, for any dyadic accuracy, close enough pairs of native vertices in that disk have uniformly small travel time). It is invariant under these similarities. For fixed \(x\ne0\) the conditional law of \(t_\gamma(0,cx)\) is therefore the law of \(c^{1-2\gamma}t_\gamma(0,x)\); the latter cannot tend to zero as \(c\downarrow0\) by the preceding positive-distance bound. This contradicts continuity. Thus no extension exists almost surely.

## 4. The zero-speed-exponent endpoint is exactly Euclidean

For \(\gamma=0\), \(t_0\) is stationary under translations, is ergodic under a shift by any given nonzero vector (it is a measurable factor of the mixing space-time Poisson shift), and is integrable by §2. Fix \(h\ne0\). The subadditive ergodic theorem makes \(t_0(0,nh)/n\) tend a.s. to a deterministic constant. By the exact similarity law every term has the same distribution as \(t_0(0,h)\), which must consequently be deterministic. Isotropy and scale covariance make its value \(c|h|\) with a single deterministic \(c\). Stationarity, countably many rational pairs, and continuity give \(t_0(x,y)=c|x-y|\) simultaneously for all \(x,y\). Any retained native edge has graph time equal to its Euclidean length, since it can be used directly and no path beats straight length. There is a retained edge a.s. (a newer point connects at least to a nearest older point). Thus \(c=1\).

A rectifiable route realizing the shortest Euclidean length is the straight segment. This already violates the strict lower bound in (2.15) of the original SIRSN definition, and also fails its finite-length requirement: place countably many disjoint same-sized pairs of boxes on opposite sides of the origin, at growing distances along a thin horizontal strip. At any independent positive sampling intensity both boxes of infinitely many pairs are occupied almost surely by independence. The connecting segments all have a uniformly positive length in the unit disk and their supporting lines are distinct almost surely (the sampled process has no collinear triples). Their pairwise intersections have zero length, so their union has infinite length there. This establishes a genuine obstruction, not just absence of the chosen finite-graph infimum attainment.
