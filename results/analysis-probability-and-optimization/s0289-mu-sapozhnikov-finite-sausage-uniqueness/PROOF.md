# Uniqueness in the vacant set of finite-time Wiener sausages

**Theorem.** Let \(d\ge3\), \(\lambda,T,\rho>0\). From a homogeneous Poisson process of intensity \(\lambda\) in \(\mathbb R^d\), run independent Brownian motions for time \(T\), and take the union of their closed radius-\(\rho\) sausages. Its complement \(V\) almost surely has at most one unbounded connected component. Each unbounded component contains a proper continuous ray (a continuous map of \([0,\infty)\) eventually outside every bounded set). In addition, the expected number of components crossing any fixed positive-thickness annulus within that annulus is finite.

This answers the question on printed p. 708 of [Mu–Sapozhnikov, *On questions of uniqueness for the vacant set of Wiener sausages and Brownian interlacements*, PTRF 190 (2024), 703–751](https://d-nb.info/1352799782/34#page=6) (DOI [10.1007/s00440-024-01315-y](https://doi.org/10.1007/s00440-024-01315-y)). Their Theorem 6.1 proves uniqueness for **two-sided Brownian interlacements**, not for the finite-time cloud. Their deterministic Lemma 3.2 and their sharp one-ball hemiball bound (3.3) are essential inputs here. The new steps are an all-moment, two-sided safe-extension comparison for finite paths and a surface-scale count using a dyadic branching tree. The deletion part uses the continuum Burton–Keane strategy described in their introduction and §6. No claim concerns the value of the percolation threshold or zero sausage radius.

## 1. Microscopic split and safe extension

Rescale spatially by \(\rho\), replacing \(T,\lambda\) by \(T/\rho^2,\lambda\rho^d\), so the radius is 1. Write \(B_a(x)\) for the closed Euclidean ball, and use center 0 when omitted. The number of sausages meeting \(B_R\) is Poisson with finite mean at most \(\lambda\,\mathbb E|B_{R+1+\sup_{s\le T}|W_s|}|\), where \(W\) is Brownian motion from 0. Thus there are locally finitely many compact sausages, \(V\) is open, and the stationary model is ergodic under translations as a factor of the independent marked Poisson process.

We prove, for every \(\delta>0\),
\[
 \mathbb P\bigl(V\cap B_\epsilon(x)\text{ has at least two components}\bigr)
 \le C_\delta\,\epsilon^{d+1-\delta},\qquad 0<\epsilon<1/10.                 \tag{1}
\]
Put \(K=B_{1-\epsilon}\), \(U=B_2\), and \(A_e=\{z:|z|\le1+\epsilon,\ z\cdot e\ge-\epsilon\}\), \(|e|=1\). The deterministic proof of [Mu–Sapozhnikov Lemma 3.2](https://d-nb.info/1352799782/34#page=28) applies to any collection of center ranges: a split in \(B_\epsilon\) implies that \(K\) is unvisited and every \(A_e\) is visited. Indeed a center in \(K\) covers the whole ball; the remaining implication in that lemma only uses the set of sausage centers, not path lengths. Only trajectories visiting \(U\) can be relevant. The cap event for finitely many such segments is measurable: their union of center points in \(B_{1+\epsilon}\) is compact, and its maximum scalar product is continuous in the cap direction; if the union is empty the cap event is false.

Condition on no finite center path hitting \(K\). The surviving finite segments hitting \(U\) form a Poisson cloud with intensity \(\lambda\,dx\,P_x(dW_{[0,T]})\) restricted to those two requirements, by disjoint Poisson restrictions. Its total intensity is finite by the maximal-displacement bound. Independently extend each segment backward from its start and forward from its endpoint by the Brownian law conditioned never to hit \(K\). Appending these tails preserves all cap visits and keeps the entire two-sided path off \(K\). The conditioned tails are well-defined since the endpoint heights
\[
 h(z)=h_\epsilon(z)=P_z(H_K=\infty)
       =1-\bigl((1-\epsilon)/|z|\bigr)^{d-2}
\]
are positive everywhere off \(K\).

## 2. The intensity of the extended cloud

Let \(\nu\) be the standard intensity on oriented, time-shifted, two-sided Brownian interlacement paths (generator \(\Delta/2\)). Put \(\nu_E=\mathbf1_{\{\text{hit }U,\ \text{avoid }K\}}\nu\). If \(w\) is any representative of a trajectory, define the shift-invariant weight
\[
 I_T(w)=\{s:w([s,s+T])\cap U\ne\varnothing\},\qquad
 L(w)=\int_{I_T(w)}\frac{ds}{h(w_s)h(w_{s+T})}.                             \tag{2}
\]
The Poisson intensity of the extended paths modulo shift is exactly
\[
                             \lambda L(w)\,\nu_E(dw).                       \tag{3}
\]

Here is the rooting identity needed for (3). Write \(m=\int_{\mathbb R^d}dx\,P_x^{\rm bi}\), where the independent past and future at time zero are ordinary Brownian motions started at \(x\) (the past runs backward). Restricted to roots whose ensuing \(T\)-segment hits \(U\), \(m\) equals \(\nu|_{\mathrm{hit}\ U}\) integrated over Lebesgue roots in \(I_T\). Indeed, under \(m\) such a path has a last visit of \(U\) at some \(t\ge0\). For \(t>0\), ordinary Brownian last-exit decomposition gives \(p_t(x,z)\,dt\,e_U(dz)\), with a bridge before that visit and an independent conditioned avoiding side after it. Use [Sznitman, *On scaling limits and Brownian interlacements*, last-exit decomposition at (2.10) and the reversibility of the interlacement chart in Remark 2.3(1)](https://ethz.ch/content/dam/ethz/special-interest/math/department/Research/Research_Groups/Sznitman/Publications/2013_scalinglimits.pdf#page=10). Reversing the bridge and integrating \(x\) gives the length-\(t\) law of a Brownian motion from \(z\); the independent pre-zero continuation then completes that ordinary Brownian side. The other side is the conditioned avoiding side. This is precisely the last-hit chart of \(\nu|_{\mathrm{hit}\ U}\), with the original root placed at time \(-t\) relative to last hit. The ensuing-segment constraint keeps exactly the roots in \(I_T\). A root at last hit has zero Lebesgue mass and also zero \(m\)-mass (its position would be on \(\partial U\)). In particular, no strong Markov assertion at a last-exit time is being used.

Under \(m\), conditional on a prescribed segment off \(K\), the two ordinary tails avoid \(K\) independently with probabilities \(h(w_0)\), \(h(w_T)\). On this event the conditional tails have exactly the laws specified in §1. Thus restrict the rooting identity to whole paths off \(K\), divide by \(h(w_0)h(w_T)\), and push forward to unrooted paths. This proves (3) by independent marking and mapping of Poisson processes. The rooting identities are identities of measures (or may be tested on nonnegative measurable functions); the first- and last-hit charts of \(U\) give measurable representatives, and (2) is a measurable time integral.

### Uniform moments of the weight

For every finite \(q\ge1\),
\[
                     \sup_{0<\epsilon<1/10}\int L^q\,d\nu_E<\infty.         \tag{4}
\]
In the **first** entrance chart at \(U\), the past stays outside \(U\), and the starting measure on \(\partial U\) is \(h(2)e_U\), of uniformly bounded mass. The future is the \(h\)-transform of Brownian motion killed at \(K\). Its starting height \(h(2)\) is bounded below by \(1-2^{2-d}>0\), uniformly in \(\epsilon\).

Split visits of \(U\) into successive intervals from entrance at \(\partial B_2\) up to first subsequent hit of \(\partial B_3\). Starting at \(\partial B_2\), each duration has uniformly bounded moments of every order, since its tail is at most \(h(2)^{-1}\) times the ordinary Brownian exit-time tail from \(B_3\); the latter is uniformly exponential by the Markov property in fixed time increments. The probability of a further return from \(\partial B_3\) to \(B_2\) is \((2/3)^{d-2} h(2)/h(3)\le(2/3)^{d-2}<1\), by the transform and the ordinary sphere hitting law. Every permitted root is in one of these intervals padded by \(T\) on the left. The \(L^q\)-norm of the \(i\)th padded duration, taken as zero if the interval is absent, is bounded by \(C_q(2/3)^{(d-2)(i-1)/q}\). Summing those norms bounds all moments of \(|I_T|\), including roots that precede the first hit.

Since \(h\) is uniformly positive outside \(B_{3/2}\), the arithmetic-geometric mean inequality for the two inverse squares gives
\[
                    L(w)\ \le\ C|I_T(w)|
                    +\int_{\mathbb R}\mathbf1_{\{|w_u|\le3/2\}} h(w_u)^{-2}\,du.
\]
Only the forward \(h\)-process contributes to the last integral. For \(0<b<1\) set \(f=h^{-b}\). Its generator is \(\mathcal L^h=\tfrac12\Delta+\nabla\log h\cdot\nabla\), so using \(\Delta h=0\),
\[
 \mathcal L^h f=-\frac{b(1-b)}{2} f\,\frac{|\nabla h|^2}{h^2}.
\]
Itô's formula, localized on compact annuli of the exterior and then Fatou's lemma, shows that
\[
 f(X_t)\exp\left(\frac{b(1-b)}2\int_0^t
                          \frac{|\nabla h(X_u)|^2}{h(X_u)^2}\,du\right)
\]
is a nonnegative local martingale and hence a supermartingale. The transform is the law of Brownian motion conditioned on the positive-probability event \(H_K=\infty\), so it has no finite explosion or hit of \(K\). Since \(f\ge1\) and its initial value is at most \((1-2^{2-d})^{-b}\), the full-time integral in the exponential has a bounded exponential moment, by monotone convergence in \(t\). On \(1-\epsilon<|z|\le3/2\) the radial derivative \((d-2)(1-\epsilon)^{d-2}|z|^{1-d}\) is bounded below uniformly by a positive constant. This proves (4), despite the singular heights of segments that barely avoid \(K\).

### Hemiball probability after change of measure

The Poisson process of intensity \(\nu_E\) is the level-one reference interlacement cloud restricted to \(U\)-hitting trajectories, conditioned on no hit of \(K\); the conditioning costs at most a constant since its probability is \(\exp(-\operatorname{cap}(K))\). In the unconditioned reference cloud, the number of paths hitting \(B_{1+\epsilon}\) is Poisson with bounded parameter. Conditional on the number, use the first entrance chart at that ball: the marks' future paths are independent Brownian motions started uniformly on its sphere and their pasts do not visit the ball. For \(1\le k\le d\), the probability of all the cap visits and no hit of \(K\) is bounded by \(C\epsilon^{d+1}\log^a(1/\epsilon)\) by [Mu–Sapozhnikov (3.3)](https://d-nb.info/1352799782/34#page=30), the rescaled form of their Theorem 2.2. For \(k\ge d+1\), avoidance alone has conditional probability at most \((C_d\epsilon)^k\), by independent sphere-started paths, so the total contribution is \(O(\epsilon^{d+1})\) as \(\epsilon\downarrow0\). With zero paths the cap event is false. Thus the cap event has probability \(O(\epsilon^{d+1}\log^a(1/\epsilon))\) under the reference process of intensity \(\nu_E\).

For a reference configuration of paths \(w_i\), the likelihood ratio of (3) is
\[
 \exp\left(\nu_E(\mathcal W)-\lambda\int L\,d\nu_E\right)
                          \prod_i \lambda L(w_i).
\]
Its \(q\)th moment is bounded uniformly in \(\epsilon\) for each finite \(q>1\), by the finite Poisson product formula and (4). Hölder therefore bounds the cap probability for (3) by \(C_q(\epsilon^{d+1}\log^a(1/\epsilon))^{1-1/q}\). This also bounds the conditional split probability from §1, since original segment visits are retained by the extensions. A split implies the conditioning event, so the bound holds unconditionally. Choosing \(q\) sufficiently large and absorbing the logarithm proves (1).

## 3. From microscopic splitting to finite mean crossing counts

Choose \(\delta\) so that \(\kappa=d+1-\delta>d-1\). At each scale \(2^{-j}\), partition an intermediate sphere \(S\) of radius \(s>0\) into patches by half-open Euclidean dyadic cubes. The partitions are nested, each patch having at most \(2^d\) children, and the number of nonempty patches at level \(j\) is at most \(C_d(s+1)^{d-1}2^{j(d-1)}\) for \(j\ge0\), by the volume of a sphere's neighborhood of width \(C_d 2^{-j}\). Start at a scale small enough that each patch's enclosing ball of radius \(C_d2^{-j}\) lies within the annulus. For any finite family of distinct annular-crossing components, choose one point of each on \(S\). The resulting representative tree eventually separates all chosen points. Its leaf count is at most its number of initial patches plus \(2^d-1\) times the number of branching patches. At any branching patch two different components meet the enclosing ball; they cannot connect inside \(V\) intersected with this ball, which lies wholly inside the annulus. So each branching patch is charged to a deterministic split event for its enclosing ball. By (1), the expected total count of these events is bounded by a constant times \((s+1)^{d-1}\sum_{j\ge j_0}2^{-j(\kappa-d+1)}\), finite. The same deterministic bound applies to all finite families; it gives finite expectation for the number of annular-crossing components.

We will also need the surface-order bound
\[
 \mathbb E|Y_n|\le C(n+1)^{d-1},\quad
 Y_n=\{\text{unbounded components of }V\cap\{|x|\ge n\}
                              \text{ meeting }\partial B_n\}.             \tag{5}
\]
Use the same dyadic count with representatives on the sphere of radius \(n+1\), and a fixed initial scale so that all enclosing balls lie outside \(B_n\). Every component in \(Y_n\) meets the sphere of radius \(n+1\), and different components still force a local split. This proves (5) without identifying an exterior component of a large sphere with a component outside a small ball.

## 4. Deletion and continuum branching

Some topological details are useful. Intersections of \(V\) with closed balls, shells, and closed exteriors are open relative to those locally path-connected domains, so their components are path connected. The preceding annular finiteness holds almost surely simultaneously for all integer radii, and for all fixed centers/radii needed below. The connectivity and count events used here are measurable: use countable bases of relatively open connected patches with compact closures in the fixed ambient domain, take patches whose closures lie in \(V\), and test finite chains and intersection with successively larger radii. For open subsets obtained on removing a connected clipped-ball component, the same countable tests apply: compact patches in \(V\) avoid the removed relatively closed component if and only if a sufficiently small basis neighborhood closure in \(V\) avoids it, locally point by point. Membership in the clipped component is itself a countable chain test in the clipped ball. Equivalently, on the event that the center is in \(V\), that component is a countable union of relative basis patches whose closures in the clipped ball lie in \(V\) and which connect to the center by such chains. These tests also express the splitting, crossing and trifurcation events via countable connected bases.

**Proper rays and capture.** Every unbounded component \(C\) of \(V\) contains a proper ray. To see this, choose a point in \(C\) and take a sphere containing it in its interior. Paths from that point to arbitrarily distant points, clipped after their last visit of this sphere, lie in exterior components meeting it. Only finitely many such components can reach the sphere one unit farther: extract a crossing of the intervening annulus from each. Thus some exterior component is itself unbounded. Repeat inside that component with a larger sphere (containing a chosen starter), and concatenate paths in the successive nested components. The concatenation eventually lies outside each fixed sphere. The same reasoning applies to an unbounded component of \(C\setminus S\) when \(S\) is bounded and relatively closed in \(C\): start beyond a sphere containing \(S\), where all exterior connected pieces in question are unmodified. At each step connectedness implies that an exterior component of \(V\) intersecting the selected piece is contained in it.

For \(x\in C\) and a bounded ball \(B_R(x)\), there exists \(t>R\) so that \(C\cap B_R(x)\) is contained in the component \(S_{x,t}\) of \(x\) in \(C\cap B_t(x)\). Indeed choose \(R'>R\). Any component of \(C\cap B_{R'}(x)\) meeting \(B_R(x)\) but not containing \(x\) must reach \(\partial B_{R'}(x)\): follow a path in \(C\) to \(x\) up to first reaching the outer sphere. Distinct such components contain distinct \(V\)-crossings of the shell between \(R\) and \(R'\). There are only finitely many. Connect one representative of each to \(x\) by paths in \(C\) and take \(t\) sufficiently large to contain them all. For the use at the origin it suffices to take integer radii. Note that \(S_{x,t}\) is connected and relatively closed in \(C\), since a component of a closed subset is relatively closed.

**Deletion.** Delete all sausages meeting a fixed \(B_r\). Only finitely many are deleted, and the new soup has precisely the law of the original soup conditioned on no sausage meeting \(B_r\), by independence of disjoint Poisson restrictions. In particular its law is absolutely continuous relative to the original. Given a configuration, the modification changes \(V\) only in some bounded ball containing the deleted sausages. It cannot create an unbounded component without an old one: a proper ray in a new unbounded component has a tail outside that ball, and this tail lies in an old unbounded component. Here proper rays apply to both configurations by absolute continuity.

The number \(N\) of unbounded components is a constant almost surely by ergodicity. If \(2\le N<\infty\), for some deterministic \(r\) there is positive probability that all \(N\) meet \(B_r\). Deleting as above clears \(B_r\), merges those components, and cannot create another. This contradicts absolute continuity. If \(N=\infty\), choose deterministic \(r\) such that at least three old unbounded components meet \(B_r\) with positive probability. After deletion the component \(C\) of 0 contains them all. Take a ball \(B_R\) containing the removed sausages. The proper ray tails of the three old components, outside \(B_R\), belong to distinct components of \(C\setminus B_R\), since the configuration there is unchanged. Choose \(t>R\) by capture so \(C\cap B_R\subset S_{0,t}\). Those tails, shortened to avoid \(B_t\), belong to at least three distinct unbounded components of \(C\setminus S_{0,t}\). Some fixed integer \(t\) has this property with positive probability in the modified law and therefore in the original law. Call such a center \(x\), with the same radius \(t\), a trifurcation.

**Deterministic counting.** Place centers on a fixed grid of spacing greater than \(2t\) in \(B_{n-t-1}\). For each trifurcation \(x\) its cut \(S_x=S_{x,t}\) lies strictly inside \(B_n\), and the cuts are disjoint. In each global component \(C\), let \(Y_C\) be the members of \(Y_n\) contained in \(C\). A cut partitions \(Y_C\) by the components of \(C\setminus S_x\). There are at least three nonempty blocks: each unbounded component of the complement of the cut has a proper ray, and its tail beyond \(B_n\) belongs to an exterior component touching \(\partial B_n\). For this last assertion take a path in \(C\) from a point on the tail to the cut and stop at first hit of \(\partial B_n\); until then it stays outside and hence avoids the cut.

Two such partitions have blocks whose union is \(Y_C\). In fact \(S_y\) lies in one connected component \(K_x\) of \(C\setminus S_x\), and \(S_x\) lies in one \(K_y\) of \(C\setminus S_y\). An exterior arm not in \(K_x\) can be joined to \(S_x\) by a path stopped on its first hit of \(S_x\); this path avoids \(S_y\) because before its endpoint it stays in a component other than \(K_x\). Thus every such arm lies in \(K_y\). Both corresponding blocks are nonempty because the other partition has at least three blocks. The partitions cannot be equal, since two blocks of one partition with at least three blocks do not cover the set.

For a finite set \(Y\), any family of distinct partitions with at least three blocks, pairwise compatible in this sense, has size at most \(|Y|-2\) (if there is any partition). Proof by induction: choose a partition with blocks \(A_1,\ldots,A_k\), \(k\ge3\). Each other partition belongs to exactly one group \(i\) for which \(Y\setminus A_i\) is contained in one of its blocks. Uniqueness follows since complements of two different blocks overlap and their union is \(Y\). Within group \(i\) collapse \(Y\setminus A_i\) to one point. The induced partitions remain distinct and compatible and have the same number of blocks, so induction gives at most \(|A_i|-1\) in this group (none if \(|A_i|=1\)). The bound follows from \(1+\sum_i(|A_i|-1)\le|Y|-2\).

Summing over \(C\) bounds the number of grid trifurcations by \(|Y_n|\). By stationarity and the purported positive trifurcation probability, the expected number of these grid centers is at least \(c n^d\) for all large \(n\), contradicting (5). This rules out \(N=\infty\) and proves the theorem.
