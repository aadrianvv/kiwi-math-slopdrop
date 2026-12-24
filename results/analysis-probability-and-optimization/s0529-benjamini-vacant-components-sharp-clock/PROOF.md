# A broad Brownian vacant-set transition, and the sharp uniform clock under bounded resistance

For simple random walk on a finite connected simple graph \(G\), let \(V_G(t)\) be the number of vertices not visited at times \(0,\ldots,t\), and \(L_G(t)\) the largest connected component size in the subgraph induced by those vertices (zero if empty). All resistances give each edge one ohm; time counts steps. Benjamini's [ICM 2010 *Random Planar Metrics*, Conjecture 4.1, p. 2185](https://www.mathunion.org/fileadmin/ICM/Proceedings/ICM2010.4/ICM2010.4.pdf#page=21) proposes that on vertex-transitive graphs with uniformly bounded pairwise resistances, a largest vacant component of order \(|G|\) drops to \(o(|G|)\) before \(C|G|\) steps and within a window of width \(o(|G|)\). The author-hosted [corresponding manuscript, p. 9](https://www.stat.berkeley.edu/~aldous/206-SNET/Papers/benjamini_rpm.pdf#page=9) makes the one-ohm convention explicit too.

**Theorem.** The following statements hold.

1. Put \(G_m=C_m\square K_m\), \(n=m^2\), and \(a_m=(m+1)m^2/2\). These are transitive simple graphs with resistance diameter at most \(1/2+2/m\). For a standard real Brownian motion \(W\), jointly on every compact time interval,
   \[
   \left(\frac{L_{G_m}(\lfloor a_ms\rfloor)}{n},\frac{V_{G_m}(\lfloor a_ms\rfloor)}{n}\right)_{s\ge0}
   \ \Longrightarrow\
   \left(Q(s),Q(s)\right)_{s\ge0},\quad
   Q(s)=\left(1-\max_{v\le s}W_v+\min_{v\le s}W_v\right)_+ .
   \tag{1}
   \]
   The convergence is in the Skorokhod topology, with continuous limit. In particular \(L_{G_m}(t_m)/n\to1\) in probability whenever \(t_m=o(n^{3/2})\). For each pair of distinct fixed fractions strictly between zero and one, the time between their first downward crossings, divided by \(a_m\), converges to a strictly positive random variable. There is no sharp transition even at the correct new scale, in this precise between-fractions sense.
2. Conversely, for all transitive simple \(n\)-vertex graphs with resistance diameter at most \(R_0\), there are absolute \(c,C>0\) such that
   \[
   \frac{\mathbb E V_G(t)}n\le C\exp\!\left(-\frac{ct}{\sqrt{R_0}\,n^{3/2}}\right).
   \tag{2}
   \]
   Thus for bounded \(R_0\), any clock \(t/n^{3/2}\to\infty\) gives \(L_G(t)=o_{\mathbb P}(n)\) uniformly. The \(n^{3/2}\) uniform scale cannot be reduced: the family in (1) has a positive limiting probability of a component of size at least \(n/2\) at every fixed multiple of \(n^{3/2}\).
3. Even with bounded degree there need not be a deterministic \(Cn\) by which the largest component is \(o_{\mathbb P}(n)\). The six-regular transitive graphs \(C_{\ell^2}\square C_\ell\square C_\ell\) have bounded resistance diameter and, for every fixed \(C>0\), a uniformly positive limiting lower probability that at time \(\lfloor Cn\rfloor\) the largest vacant component has size at least \(n/2\).

These statements are independent of the starting vertex by transitivity, so apply also under the stationary start. The fixed-degree example establishes the stated failure of a high-probability deterministic linear bound, not a superlinear tightness claim. This does not contradict [Duminil-Copin–Goswami–Rodriguez–Severo–Teixeira, Theorem 1.1](https://arxiv.org/pdf/2308.07919#page=4) for equal-sided discrete tori in dimensions at least three. [Sznitman's cylinder work](https://arxiv.org/abs/0805.4516) concerns a different local limit (interlacement level driven by Brownian local time) on infinite cylinders with large finite torus base; see [its disconnection-time counterpart](https://arxiv.org/abs/0712.1497). Neither is the global vacant-fraction law in (1). The adjacent 2010 question about exponentially small *complete-coverage* probabilities is not addressed here.

## 1. The cycle of cliques and its macroscopic vacant component

Send unit current from a given vertex to uniform mass over its clique, run \(m\) parallel currents of size \(1/m\) along a shortest cycle arc to the target clique, and collect at the target. If the cliques differ, these three edge sets are disjoint; the end energies are each \((m-1)/m^2\), and the middle energy is at most \(\lfloor m/2\rfloor/m\). In the same clique its resistance is at most \(2/m\), or follows by the same two opposite spreading flows. This proves the asserted bound.

The degree is \(m+1\). At each step, independently of the past, the walk chooses a cycle edge with probability \(p_m=2/(m+1)\) and, conditional on this, takes a fair sign. Otherwise the clique coordinate changes to a uniform different value. Use independent sequences for the choices of move type, cycle signs, and clique transitions. Let \(K(t)\) count cycle jumps by step \(t\). The lift of the cycle position is \(S_{K(t)}\), where \(S\) is an ordinary simple random walk on \(\mathbb Z\), independent of the jump clock. Write
\[
 R_j=\max_{0\le k\le j}S_k-\min_{0\le k\le j}S_k,\qquad
 F_m(t)=m\left(m-\min(m,R_{K(t)}+1)\right).
\]
Nearest-neighbor motion visits exactly an interval of lifts. Thus \(F_m(t)\) is the number of vertices in the unentered cliques, which together form one connected set whenever nonempty: the unentered cycle vertices form a single complementary arc. Hence \(F_m(t)\le L_{G_m}(t)\le V_{G_m}(t)\). Also the cycle clock \(K(\lfloor a_ms\rfloor)/m^2\to s\) in probability uniformly on compact time intervals. Indeed, the centered Bernoulli count is a martingale with terminal variance \(O_T(m^2)\) at \(a_mT\); Doob's inequality proves the assertion. Donsker's theorem for \(S\), and composition with this clock, yield \(F_m(\lfloor a_ms\rfloor)/m^2\Rightarrow Q(s)\).

## 2. The upper squeeze by visited cliques, uniformly in time

Let \(D_j\) be the number of clique moves between cycle jumps \(j\) and \(j+1\), counting the initial period as \(j=0\); \(D_j\) are iid geometric counts of failures before probability \(p_m\), independent of \(S\). Hold \(j\) is on level \(S_j\) and is complete once jump \(j+1\) has occurred. From any clique coordinate other than a fixed label \(y\), the probability of avoiding \(y\) throughout a complete hold, before the next cycle jump, is exactly
\[
 \mathbb E(1-1/(m-1))^{D_j}
 =\frac{p_m}{p_m+(1-p_m)/(m-1)}=\frac23.
 \tag{3}
\]
If the label is already the starting coordinate the avoidance probability is zero. Conditional on the full lifted sign path \(S\), take any fixed \(J\) hold indices on the same lift \(i\). The conditional probability of avoiding \(y\) in all those holds is at most \((2/3)^J\), by exposing holds in chronological order and using (3) with the random entrance coordinates. We do not condition on the physical time at which the selected holds are completed.

Fix \(\delta>0\) and an integer \(\ell_\delta=\lfloor\delta m\rfloor\ge1\). For every lift \(i\), start at its first visit by \(S\), and stop on first subsequent visit to \(i\pm\ell_\delta\). The number of holds at \(i\) before that stop is geometric with success probability \(1/\ell_\delta\), by repeated strong Markov and gambler's ruin. All first visits and exits occur almost surely for \(S\) on \(\mathbb Z\). With \(J=\lceil10\log m\rceil\), call a lift bad when that number is less than \(J\). In a fixed interval of lifts \([-Am,Am]\) the expected number of bad lifts is at most \((2Am+1)J/\ell_\delta=O_{A,\delta}(\log m)\). It is therefore \(o_{\mathbb P}(m)\). For every nonbad lift in this interval choose exactly its first \(J\) holds after the first visit. Conditional on the sign path these indices are fixed, so by (3) and a union bound over the at most \((2Am+1)m\) lift/label pairs, with probability tending to one every such lift has its whole clique visited by the time these selected holds have finished. This conclusion simultaneously applies at all later physical times when these holds are complete.

If \(i\) lies at least \(\ell_\delta\) inside both ends of the lifted interval reached by step \(K(t)\), the post-first-visit exit from \([i-\ell_\delta,i+\ell_\delta]\) in the preceding definition, meaning attainment of either endpoint, occurs by \(K(t)\). Indeed, before the first visit to \(i\), the walk lies entirely on one side; the opposite far endpoint must occur after it. If the first visit is at time zero, either side suffices. All holds used before that exit are therefore complete by \(t\). At most \(2\ell_\delta\) of the distinct visited residues have no representative among the deep interior lifts; this follows by counting the removed end bands on the integer line, and remains true if the interval wraps the cycle. At most the total number of bad lifts can in addition fail to have a good interior representative. Thus, on the event that the lifted process stays in \([-Am,Am]\) until a given horizon, simultaneously at every time \(t\) up to it,
\[
 0\le V_{G_m}(t)-F_m(t)\le
 m\bigl(2\ell_\delta+\#\{\text{bad lifts in }[-Am,Am]\}\bigr)
 \tag{4}
\]
apart from the vanishing coupon-error probability. The clock and path invariance principle make the probability of leaving the interval up to \(a_m T\) arbitrarily small by choosing \(A\) large. Taking \(\delta\downarrow0\) gives uniform vanishing of the normalized error on each compact scaled-time interval. This proves (1) for both observables, including \(s=0\). It also proves \(L/n\to1\) for \(t_m=o(a_m)\), or this follows directly by Doob on the lifted Bernoulli steps.

For \(\eta\in(0,1)\), the first time \(Q\le\eta\) is the first Brownian range hit of \(1-\eta\). The range is continuous and after this stopping time exceeds that level immediately almost surely: the path is at a range endpoint at the hit, and its future Brownian increments immediately move beyond that endpoint. The range eventually reaches any positive level. These facts give continuity of the first-crossing functional here, and simultaneous convergence for any two such thresholds from (1). Their limit times are distinct almost surely by continuity of the Brownian range. For any finite \(s>0\), Brownian motion has positive probability to stay strictly inside \((-1/4,1/4)\) up to \(s\), giving positive probability that \(Q(s)>1/2\).

## 3. A universal resistance bound and the upper clock

We include the simple-graph resistance estimate needed for (2). For any connected simple \(n\)-vertex graph of minimum degree \(d\ge2\) and **edge** connectivity \(\kappa\), the estimate is
\[
 \max_{x,y}R_{\mathrm{eff}}(x,y)\ \le\ C_1 n/(d\kappa).
 \tag{5}
\]
Consider unit current between \(x,y\), with the vertex voltages sorted increasingly over all ranks. The maximum principle puts extrema at the terminals; every threshold strictly between terminal voltages has total uphill crossing current one in absolute value. For ranks \(i<j\), \(j-i\le\lfloor d/2\rfloor\), write \(u_i,u_j\) for their voltages and \(\Delta=u_j-u_i>0\). Every vertex with voltage in the middle half of this interval is strictly between these ranks, with at least \(d/2\) neighbors outside them by simplicity; edges to those neighbors have voltage drop at least \(\Delta/4\). They cross the lower or upper threshold chosen just outside the middle half, so across all middle vertices these currents total at most two, and their count is at most \(16/(d\Delta)\). The midpoint cut has at most \(4/\Delta\) edges with voltage drop at least \(\Delta/4\). Its remaining edges have both endpoints in the middle half, so there are at most \(d\cdot16/(2d\Delta)=8/\Delta\) of them if the graph is \(d\)-regular. For the general minimum-degree version of (5), use instead that the number of middle vertices is at most \(\lfloor d/2\rfloor\) and the graph is simple, giving the same bound. Ties at the midpoint do not affect this count; define one side by strict voltage comparison. Thus this cut has at most \(12/\Delta\) edges, at least \(\kappa\). Summing the voltage increments over blocks of rank gap \(\lfloor d/2\rfloor\), with a last shorter block, gives (5). This is the resistance estimate of the [earlier log-free edge-connectivity companion](../s0384-aldous-fill-sharp-isoperimetric-commute/sauerwald-zanetti-edge-connectivity-log-free-commute.md), recalled here for completeness. [Sauerwald–Zanetti (ICALP 2019), Theorem 6.3](https://drops.dagstuhl.de/storage/00lipics/lipics-vol132-icalp2019/LIPIcs.ICALP.2019.93/LIPIcs.ICALP.2019.93.pdf#page=13) give an earlier related bound with a logarithmic loss.

For a transitive simple \(d\)-regular graph, \(\kappa=d\). Indeed, let \(A\) be a smallest nonempty side of any minimum edge cut, so \(|A|\le n/2\). Any automorphic translate meeting \(A\) must equal \(A\), since cut submodularity applied to a proper overlap and proper union would give a smaller minimum cut side. Automorphisms mapping one vertex of \(A\) to another preserve \(A\), so every vertex of \(A\) has the same outward degree \(b\ge1\). With \(a=|A|\), simplicity gives \(d\le a-1+b\le ab=\kappa\). The reverse follows using a singleton. This uses edge, not vertex, connectivity.

The commute identity for simple walk gives \(\max_{x,y}\mathbb E_x T_y\le nd\,\max R_{\mathrm{eff}}\). From the given resistance bound and (5) this is at most
\[
 n\min(d R_0,C_1 n/d)\ \le\ \sqrt{C_1R_0}\,n^{3/2}.
\]
For the exceptional connected degree-one graph there are just two vertices and the bound is immediate after adjusting the universal constant. Uniform Markov at twice this upper bound for the mean, and the Markov property at successive such deterministic steps, give a geometric tail for \(T_y\) uniformly in the starting vertex and target. Sum over targets to obtain (2), with universal constants accounting for integer steps. This bound is a uniform extinction scale for macroscopic vacancy, not an assertion of a sharp window on arbitrary transitive graphs.

## 4. A bounded-degree obstruction to a deterministic linear clock

Put \(m=\ell^2\), \(n=m\ell^2=m^2\), and \(G=C_m\square C_\ell^2\) for \(\ell\ge3\). All revolutions here are nearest-neighbor with unit edge conductance. In Fourier modes indexed by centered representatives \((i,j,k)\), the combinatorial Laplacian eigenvalues satisfy
\[
 \lambda_{ijk}=4\sin^2(\pi i/m)
       +4\sin^2(\pi j/\ell)+4\sin^2(\pi k/\ell)
 \ \ge c\bigl((i/m)^2+(j^2+k^2)/\ell^2\bigr).
\]
The resistance between any pair is at most \(4n^{-1}\sum_{(i,j,k)\ne(0,0,0)}1/\lambda_{ijk}\), by the normalized Fourier basis. The \(j=k=0\) contribution to the sum is \(O(m^2)\). For \((j,k)\ne(0,0)\) and \(b=\sqrt{j^2+k^2}/\ell\ge1/m\), the sum over \(i\) is \(O(b^{-2}+m/b)=O(m/b)\) by integral comparison. Finally \(\sum_{(j,k)\ne(0,0)}b^{-1}=O(\ell^2)\) by shell counting in the two-dimensional index square. This proves uniform \(O(1)\) resistance diameter.

The lift of the first coordinate is now a lazy walk with increments \(+1,-1,0\) of probabilities \(1/6,1/6,2/3\), independent over steps. At time \(\lfloor Cn\rfloor=\lfloor Cm^2\rfloor\), its scaled range converges to the range of Brownian motion of variance rate \(1/3\) up to time \(C\). The range is less than \(1/2\) with positive probability. As before, all unentered layers form one component, and a scaled range strictly below \(1/2\) leaves more than half the vertices in it for large \(m\). This proves assertion 3.

## Related sharp commute-time bounds

See the [earlier reviewed edge-connectivity commute companion](../s0384-aldous-fill-sharp-isoperimetric-commute/PROOF.md) for the shared rank/cut argument. The present rank is for the distinct geometric or anisotropic scope, not a second count of that argument.
