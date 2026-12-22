# The exact quadratic constant for near-minimal Euclidean spanning trees

## 1. Statement and source

Let \(Q_n=[0,n^{1/d}]^d\), \(d\ge2\), with \(n\) independent uniform points. On their complete Euclidean graph let \(T_n\) be the MST, and set
\[
 E_n(\delta)=\min_{T':\,|T'\setminus T_n|\ge\delta n}
                   n^{-1}\bigl(\operatorname{len}(T')-\operatorname{len}(T_n)\bigr).
\]
This is Aldous–Bordenave–Lelarge Model 2 and their (3), including the deterministic bound on the number of changed edges. All limits below first take \(n\to\infty\) at fixed \(\delta\). For a unit-intensity full-space Poisson process with two points planted at \(0,z\), let \(W(0,z)\) be the least bottleneck length of a finite path between these two, not using the direct edge. Define the un-oriented excess mass per unit volume
\[
 U(x)=\frac12\int_{\mathbb R^d}\mathbb P^{0,z}(0<|z|-W(0,z)\le x)\,dz .
\]
Then \(U\) is absolutely continuous on \((0,\infty)\) and has a density admitting a finite, strictly positive limit \(A=\lim_{x\downarrow0}U'(x)\) (choosing a version of the density). Moreover,
\[
 \boxed{\displaystyle
 \lim_{\delta\downarrow0}\delta^{-2}\liminf_{n\to\infty}\mathbb E E_n(\delta)
 =
 \lim_{\delta\downarrow0}\delta^{-2}\limsup_{n\to\infty}\mathbb E E_n(\delta)
 =\frac{1}{2A}.}                                                     \tag{1}
\]
No fixed-\(\delta\) thermodynamic limit or joint \(n,\delta\) limit is needed or claimed here.

This proves the exact Model 2 counterpart of §1.2 (2) in D. Aldous, C. Bordenave and M. Lelarge, *Near-minimal spanning trees: a scaling exponent in probability models*, Ann. Inst. H. Poincaré Probab. Statist. 44 (2008), 962–976, https://doi.org/10.1214/07-AIHP138 , https://www.di.ens.fr/~lelarge/papiers/2008/AIHP138.pdf#page=3 . Their Theorem 2 bounds both sides of (1) away from zero and infinity with possibly different constants. Their Proposition 8 bounds the upper small-gap density, and their (16) gives the diagonal comparison used below. Our factor \(1/2\) corresponds to the un-oriented count of their §1.2; Proposition 8 uses a count of incident edges at a typical vertex, which is twice our mass. The independent-weight lattice proof has a different, simpler density argument. Searches for an exact prior Euclidean coefficient found the heuristic and two-sided order estimate, not this asymptotic.

## 2. The Palm pivot formula and its off-critical limit

Write \(q=te_1\) and let \(r_c\) be the critical neighbor distance for the full-space unit-rate Gilbert graph. By Alexander's simultaneous uniqueness (Prop. 2.2 and following paragraph of *Percolation and minimal spanning forests in infinite graphs*, Ann. Probab. 23 (1995), 87–104, https://www.stat.berkeley.edu/users/aldous/206-SNET/Papers/alexander.pdf#page=6 ), the Poisson Euclidean graph with edges of length at most \(r\) has at most one infinite component simultaneously at every \(r\). Adding finitely many fixed points and removing only edges between the added points does not change this assertion: the old graph is untouched and every added point has finite degree at any finite radius. If the endpoint clusters at the infimum of connection levels were distinct, one would be finite and have a positive gap to the least larger available outgoing length (inspect only outgoing lengths at most the infimum plus one). This contradicts the definition of the infimum. Thus \(W(0,q)\) is attained. Ordinary two-fold Palm configurations have distinct lengths a.s., and there is a unique bottleneck edge \(g\).

For \(t\ge r>0\), add \(0,q\) and the designated endpoints of a proposed edge \(g\) of length \(r\) to an independent unit-rate Poisson process. Let \(p(t,r;g)\) be the probability that in the graph of edges of length strictly less than \(r\), with both \(e=\{0,q\}\) and \(g\) omitted, the endpoints of \(e\) are disconnected, but become connected when the single edge \(g\) is inserted. Thus the two components of \(e\)'s endpoints are precisely the components \(g\) joins. With surface measure \(d\omega\) on \(S^{d-1}\) put
\[
 J(t,r)=r^{d-1}\int_{S^{d-1}}\!\left[
 p(t,r;\{0,r\omega\})+p(t,r;\{q,q+r\omega\})
 +\frac12\int_{\mathbb R^d}p(t,r;\{a,a+r\omega\})\,da\right]d\omega.      \tag{2}
\]
Coincident planted points in these integrals occur only on null sets and are ignored. Campbell–Mecke, then polar coordinates on the proposed edge vector, gives the exact formula
\[
 U(x)=\frac{|S^{d-1}|}{2}\int_0^\infty\int_r^{r+x}
                          t^{d-1} J(t,r)\,dt\,dr.                     \tag{3}
\]
Indeed for fixed \(t\), whenever \(W<t\) its unique bottleneck contributes exactly one pivot, at \(r=W\); the two single-point Palm terms and the unordered two-point term exhaust the edges other than \(e\). Ties at fixed \(t\) have probability zero. Formula (3), with \(t=r+s\), gives absolute continuity once local finiteness is confirmed below.

For fixed \(r>0\), as \(t\downarrow r\) in any term of (2), only the planted point \(q\), and possibly \(q+r\omega\), moves. Their incident edges at the fixed cutoff \(r\) are eventually unchanged a.s.: locally there are only finitely many possible neighbors and no exact distance \(r\) with a Poisson point. Among the other planted distances, only the two omitted edges \(e,g\) can equal \(r\) identically; any other equalities have zero parameter measure in \(a,\omega\). For instance, with three planted points the non-omitted length equals \(r\) only on a codimension-one latitude of the unit sphere. Thus the pivotality indicator converges pointwise, before asking about the diameter of a connection path.

For domination of the \(a\)-integral, fix a compact set of \(r\)'s away from \(0,r_c\), and \(r\le t\le r+1\). If a two-new-point pivot far from \(0,q\) is realized, one of the two clusters it joins is finite. That cluster contains one of \(0,q\); follow a path from that endpoint to the first point of \(g\) visited. Up to the last step it lies in the one-point Palm cluster of that endpoint, with neither \(g\) endpoint nor the other endpoint of \(e\) used. That one-point Palm cluster is finite and has radius at least \(|a|-2r-t\). The probability of this event is bounded by \(C\exp(-c|a|)\), uniformly on the compact parameter range. Here are precise inputs:
- Below \(r_c\), rescale to fixed radius balls of radius \(1/2\) at intensity \(r^d\), and use the subcritical exponential arm bound of Duminil-Copin–Raoufi–Tassion, [Theorems 1.2 and 1.4](https://www.numdam.org/item/10.5802/ahl.43.pdf). Monotonic coupling to the largest subcritical intensity in the range is uniform. Adding a deterministic ball at the origin causes only a finite union bound of ordinary arms: a finite deterministic net in a bounded ball meets every ball of radius \(1/2\) touching the origin ball.
- Above \(r_c\), Last–Penrose–Zuyev, *On the capacity functional of the infinite cluster of a Boolean model*, [Lemma 4.2, (4.5)](https://arxiv.org/pdf/1601.04945#page=11), provides uniform exponential stabilization near any fixed supercritical intensity, with \(F=\lambda\delta_{1/2}\), \(G=\pm\delta_{1/2}\), a fixed supercritical \((1-\epsilon)F\), and compact \(L\) equal to the closed deterministic origin ball. A long finite origin component means \(Z_L\) in their notation extends far but cannot meet the baseline infinite cluster, so both candidate stabilization radii are large. Cover the compact intensity range by finitely many such neighborhoods; undo the bounded rescaling. This is a finite-cluster diameter bound and does not use supercritical vacant nonpercolation.

Thus on any compact \(K\subset(0,\infty)\setminus\{r_c\}\), dominated convergence gives
\[
 \lim_{s\downarrow0}\int_K(r+s)^{d-1}J(r+s,r)\,dr
                  =\int_K r^{d-1}J(r,r)\,dr.                         \tag{4}
\]

We will also use a *local certificate* in the integrands. For \(r\in K\), \(0\le t-r\le1\), take a radius \(R\) ball \(B\) centered at the midpoint of \(e\). Require that (i) within \(B\), adding \(g\) to the strict-radius-\(r\) graph connects the endpoints; (ii) they are disconnected before adding it, and one endpoint's component in \(B\) is contained in its concentric radius \(R-r\) open ball. This is a sufficient certificate for the exact same pivot even in the infinite graph (and in any containing finite graph), because that component cannot meet an outside vertex by an edge shorter than \(r\). Conversely a pivot is eventually certified as \(R\to\infty\): there is a finite path after adding \(g\) and a finite component before adding it. At fixed large \(R\), almost every choice has no boundary ties among these finitely many points; \(q\) and the other moving endpoint have locally eventually constant adjacencies and memberships in the two balls. Consequently (4) holds also for the certified pivot kernel \(J_R\). Its diagonal integral tends to the unrestricted integral on \(K\) by dominated convergence as \(R\to\infty\). This does not require monotonicity in a chosen radius.

## 3. No loss of first-order mass at the critical radius or at infinity

Write \(C(t,r)=\mathbb P^{0,te_1}(0\leftrightarrow te_1\text{ at strict radius }r,\text{ excluding their direct edge})\), \(0<r\le t\), and \(C(t,r)=0\) for \(r\le0\). Let \(F(t)=C(t,t)\), \(F(0)=0\). Rescaling to the fixed radius-one model with endpoints \(0,e_1\) gives that \(F\) increases in \(t\) (the intensity becomes \(t^d\)). It is continuous at every deterministic \(t>0\). To see this, couple intensities by birth marks on a single Poisson process with intensity ranging over a bounded interval. Connection at the given mark level has a finite path, whose marks are all strictly smaller a.s., proving left continuity. Disconnection has a finite component at one endpoint by ordinary uniqueness at that level. Only finitely many marks up to one larger intensity can give it a new adjoining point, and none is at the current level. This gives right continuity, including at \(r_c\) without assuming absence of a critical infinite component. Near zero use \(F(t)\le \mathbb P(\Phi(B(0,t))\ne0)\). For large \(t\), \(1-F(t)\le e^{-ct^d}\) by the two-step detour through the intersection of the two endpoint balls.

We use a uniform strip comparison, slightly stronger than is needed to identify \(U(x)/x\). Put \(F_s(t)=C(t,t-s)\) for \(t\ge0,s\ge0\), extended by zero for \(t<0\). For \(s\ge0,h>0\), set
\[
 F_s(t)-F_{s+h}(t)
 =F_s(t)-F_s(t-h)+[C(t-h,t-s-h)-C(t,t-s-h)],                         \tag{5}
\]
with the bracket zero if \(t\le s+h\). For the bracket, one can first explore the cluster of \(0\) without planting the second endpoint. A change of endpoint can alter connection only if the symmetric difference of the two radius-\((t-s-h)\) endpoint balls contains a Poisson point. Its volume is at most \(C_d h t^{d-1}\). If \(t\ge4(s+h)\), then independently the common lens intersected with the ball about \(0\) contains a ball of radius at least \(t/8\), disjoint from the symmetric difference. A point there connects to both destinations, making the bracket zero. The bound for the bracket can therefore be multiplied by \(e^{-ct^d}\) in that range. These arguments also give \(1-F_s(t)\le e^{-ct^d}\) for \(t\ge4s\). Setting \(s=0\) in (5) shows \(F_s\to F\) uniformly on compact \(t\)-intervals as \(s\downarrow0\), by continuity of \(F\) and the symmetric-difference bound.

Here are the weighted bounds explicitly. With \(w(t)=t^{d-1}\), integrate (5) over \([a,b]\subset(0,\infty)\). In the first difference after shifting variables, the interior term has the nonpositive factor \(w(u)-w(u+h)\); the upper and lower boundary strips have length \(h\). Thus the limsup of this contribution divided by \(h\) as \(s+h\downarrow0\) is at most \(w(b)F(b)-w(a)F(a)\). The bracket divided by \(h\) contributes at most \(C\int_a^b t^{2d-2}dt\). Whenever \([a,b]\) shrinks about \(r_c\), the sum goes to zero by continuity. The same argument on \([0,b]\), with the negative-argument extension by zero, gives a bound tending to zero with \(b\downarrow0\) (upper boundary at most \(w(b)F(b)\)). For \([b,\infty)\), write the first difference using \(1-F_s\): its integral is bounded by the upper estimate on \([b-h,b]\) times \(h\), plus
\[
       \int_b^\infty (w(u+h)-w(u))(1-F_s(u))\,du.
\]
Both divided by \(h\) tend uniformly to zero as \(b\to\infty\) by the exponential bound. The bracket has the same property. Notice that \(F_s(t)-F_{s+h}(t)\ge0\) for every \(t\).

By (3), the \(s\)-to-\(s+h\) gap mass has \(t-r\in[s,s+h]\); if \(r\) is within an excluded set near \(0,r_c,\infty\), then \(t\) is in its \((s+h)\)-expansion. The bounds just proved, together with (4) on the complementary compact set, imply that the finite positive limit of \((U(s+h)-U(s))/h\) exists as \(s+h\downarrow0\) and equals
\[
                 A=\frac{|S^{d-1}|}{2}\int_0^\infty r^{d-1}J(r,r)\,dr.
\]
The integral is finite by compact exhaustion and the same bounds. It is positive already from the term \(g=\{0,r\omega\}\): plant \(r\omega\) within distance strictly less than \(r\) of \(re_1\), an open cap of directions, and require no background point in \(B(0,r)\). Then \(0\) is isolated before adding \(g\), and afterwards connected. Formula (3) gives an absolutely continuous measure on \((0,\infty)\) (its finite-on-bounded-intervals mass also follows directly from the large-\(t\) lens bound for \(t\ge4x\)). The uniform divided-difference conclusion and differentiation give a version of its density tending to \(A\) at zero. Finally, if \(U_{R,K}(x)\) counts only the locally certified pivots with \(r\in K\), then
\[
 U_{R,K}(x)=A_{R,K}x+o(x),\quad
 K_{R,K}(x):=\int_0^x s\,dU_{R,K}(s)=\tfrac12A_{R,K}x^2+o(x),
 \quad \lim_{K\uparrow(0,\infty)\setminus\{r_c\}}\lim_{R\to\infty}A_{R,K}=A
                                                                    \tag{6}
\]
(New \(x\downarrow0\) for each fixed pair \(R,K\)). One can take \(K\) to be two compact intervals exhausting the sets on the two sides of \(r_c\).

## 4. Finite transfer, overlaps, and optimization

**Lower bound and finite binomial transfer.** For \(e\) outside a finite MST let \(\Delta_e=|e|-W_e>0\), with \(W_e\) computed in that finite complete graph minus \(e\). The greatest edge on the MST path of \(e\) is \(W_e\), by the minimum cut comparison. Any spanning competitor \(T'\) satisfies
\[
 \operatorname{len}(T')-\operatorname{len}(T_n)\ge
                              \sum_{e\in T'\setminus T_n}\Delta_e.
\]
For completeness, the fundamental-path matrix over \(\mathbb F_2\) with columns \(T'\setminus T_n\) and rows \(T_n\setminus T'\) is nonsingular: a kernel vector would give a nonempty symmetric difference of fundamental cycles contained in \(T'\). Its determinant gives a matching of old edges to new edges along their paths, each matched length at most its new edge's threshold. For \(\psi_x(v)=(x-v)\mathbf1_{0<v\le x}\), we get
\[
                E_n(\delta)\ge\delta x-\frac1n\sum_e\psi_x(\Delta_e).
\]
The expected empirical sum converges to \(\int_0^x U(u)\,du\). Here is a direct binomial justification. In the two-fold binomial Palm representation plant endpoints \(y,y+z\) in \(Q_n\); the remainder has \(n-2\) independent uniform points. At bounded distances from \(y\) it converges in total variation to a Poisson process whenever the fixed observation window is contained in \(Q_n\). For a fixed \(z\) and fixed strict threshold \(r\le|z|\), connection has a finite path certificate, and nonconnection has a finite endpoint component whose radius-\(r\) neighbors can be examined inside some finite ball, by uniqueness at that threshold. These certificates exhaust a.s. the Poisson possibilities, so the finite connection probabilities converge uniformly in interior \(y\) after taking the window large. This applies to the two thresholds defining each gap event in the layer cake. Boundary \(y\)'s have relative volume \(o(1)\) at fixed window. For \(|z|=t\ge4x\), the near-gap event is impossible if there is a point in the common lens of the endpoint balls of radius \(t-x\); the intersection with the cube still has volume at least \(c_d t^d\). Indeed a ball of radius \(t/8\) about the midpoint lies in the lens; from that midpoint choose in each coordinate the inward direction with available length at least half the side of \(Q_n\), and put inside that orthant a cube of side \(t/(8\sqrt d)\). The binomial vacancy bound is \(C\exp(-ct^d)\) uniformly in \(n\ge4\). This integrable bound justifies the full displacement integral for each fixed \(x\). The binomial pair sum carries the factor \((1-1/n)/2\) when the first endpoint is averaged with \(dy/n\). Thus no independence of finite gaps or assumptions about near-critical finite windows are needed. The lower bound follows with \(x=\delta/A\).

**Upper bound and collision estimate.** Fix \(R,K\) with \(A_{R,K}>0\), and choose edges with certified positive gap at most \(x\), with their witness balls contained in \(Q_n\). The empirical count and empirical sum of gaps per vertex converge in probability and in mean to \(U_{R,K}(x)\) and \(K_{R,K}(x)\). This is a local law of large numbers even for binomial input: attribute scores to the unit cell of the midpoint, restrict to interior cells, and bound the score by a fixed polynomial of the number of points in a fixed-size enlargement. Binomial counts in these enlargements have all moments uniformly bounded. For disjoint enlargements the two-region binomial law converges uniformly in cell locations in total variation to the independent Poisson pair, since the two volumes are fixed and conditional on the counts the two uniform samples are independent. Uniform moment bounds imply covariance \(o(1)\) uniformly on the disjoint pairs. There are \(O(n)\) overlapping pairs with bounded covariance and \(o(n)\) discarded boundary cells. This proves the asserted law in \(L^2\).

The only necessary exclusions are pairs of candidate edges \(e,e'\) with the same bottleneck \(g\). When this happens both proposed edge lengths strictly exceed \(r=|g|\), and each candidate's witnessing path uses only strict-shorter edges and the single \(g\). Hence both witnesses avoid both proposed edges. All endpoints of the three distinct edges lie in a bounded neighborhood of \(g\), and \(|e|,|e'|\in(r,r+x]\). The expected collision count per unit volume is \(O_{R,K}(x^2)\), by the finite Campbell–Mecke sum over possible identifications of these at most six vertices, as follows. If the three-edge graph is a forest, use its independent edge displacement coordinates and one base vertex per component. The two shell integrations, conditional on the displacement of \(g\), each have volume \(O_K(x)\). Relative root placements stay bounded. The only nonforest case is a triangle. Given the endpoints of \(g\), the third point belongs to the intersection of spherical shells of width \(x\) at distance \(r\) from both endpoints. For \(r\) in the fixed compact \(K\) bounded away from zero, these shells intersect transversally for \(x\) sufficiently small. Explicitly its axial coordinate is \((t_1^2-t_2^2+r^2)/(2r)\) and radial coordinate \(\sqrt{t_1^2-\mathrm{axial}^2}\asymp r\), where \(t_1,t_2\) are the two lengths. The Jacobian in \(t_1,t_2\) including the transverse polar factor is bounded there, so the intersection has volume \(O_K(x^2)\) also for \(d=2\). This bounds collision probability intensity without assuming any independence of the two near-excess events. Collision counts themselves satisfy the same local binomial law, attributing them by the midpoint of \(g\). Keeping one proposal per old maximum discards at most the collision count.

Simultaneous exchanges with different maxima are always valid even if the paths intersect: the corresponding path matrix, rows the proposed deleted maxima and columns the inserted edges, is triangular in the order of the old maximum lengths, with diagonal ones. By the same cycle-space argument the updated graph is acyclic and therefore a tree (unchanged edge count). Its added length is the sum of the chosen gaps.

Choose \(x=(1+\eta)\delta/A_{R,K}\) at fixed \(\eta>0\). By (6) and the collision bound the surviving density exceeds \(\delta\) for all sufficiently small fixed \(\delta\). With probability tending to one, we can exchange any \(\lceil\delta n\rceil\) surviving edges at cost per vertex at most the full candidate gap sum. There is a bounded-cost fallback for \(\delta<1/5\) uniformly over configurations and large \(n\). A Hamiltonian path of length \(O_d(n)\) exists deterministically in the volume-\(n\) cube: visit all grid cells of diameter at most \(\sqrt d\) along a grid tree walk and detour to their points, then shortcut. Split consecutive path vertices into disjoint triples, and pick a non-MST triangle edge in each. These edges form a matching of length at most the Hamiltonian path length and with at least \(\lfloor n/3\rfloor\) edges outside the MST. Extend it to a tree using path edges. The resulting normalized increase is bounded independently of the input, so its expected contribution on the fallback event tends to zero at each fixed \(\delta\). We obtain
\[
     \limsup_n\mathbb E E_n(\delta)\le K_{R,K}((1+\eta)\delta/A_{R,K}).
\]
Now send \(\delta\downarrow0\), then \(\eta\downarrow0\), then exhaust the pivot integral as in (6). Together with the lower bound this proves (1).
