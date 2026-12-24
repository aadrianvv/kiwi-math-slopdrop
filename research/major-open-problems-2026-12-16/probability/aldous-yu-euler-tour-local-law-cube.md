# Local Euler-tour laws on tori and the microscopic Hamming-cube excursion

In a finite connected loopless undirected graph, replace every edge by two labelled directed arcs. A uniform Euler tour is chosen modulo cyclic rotation of its list of arcs. A cyclic tour defines a successor bijection from incoming to outgoing arcs at every vertex. At a root \(o\), each outgoing arc determines its excursion along these successors up to the first return to \(o\), including the departure and return arcs.

This note addresses two parts of the [Aldous–Yu random Eulerian circuits problem](https://www.stat.berkeley.edu/~aldous/Papers/aldous_eulerian.pdf) (1996 in conversation, 2003 on the web): the microscopic tour law for the discrete tori and the shortest-excursion example on the Hamming cube. It does not establish absence of mesoscopic excursions or a law for scaled macroscopic excursions. [Ferudun's 2026 excursion-count result](https://eulersolve.org/papers/amr-096-0015/) concerns the separate complete-graph example, by a BEST-tree hazard argument, and explicitly leaves the torus and Hamming-cube examples outside its scope.

**Torus theorem.** For each fixed \(d\ge1\), the entire successor configuration of a uniform Euler tour on the bidirected \(d\)-dimensional torus of side \(N\) converges locally in distribution as \(N\to\infty\). Every finite cylinder probability of this limiting law is given by the finite determinant in Sections 1–2. Consequently the \(2d\) labelled root-excursion lengths converge jointly in \((\mathbb N\cup\{\infty\})^{2d}\), where a tail above an increasing cutoff converges to \(\infty\). This provides the microscopic law, including the limit of the number of tiny excursions for a suitably slowly growing cutoff.

**Hamming-cube and high-degree theorem.** On every sequence of finite vertex-transitive simple graphs with degree \(D\to\infty\), the number of length-two excursions at a specified root converges to \(\operatorname{Poi}(1)\). In fact an exact finite-graph formula holds on every finite connected \(D\)-regular graph with \(D\ge2\): the set of root edges giving length-two excursions has the law of independently retaining, with probability \(1/(D-1)\), each root edge absent from a uniform spanning tree. On the \(D\)-cube there exists an absolute \(c>0\) such that with probability tending to one no root excursion has length in \([3,cD]\). In particular the probability that the shortest length is two tends to \(1-e^{-1}\), and otherwise the shortest length is at least \(cD\) with conditional probability tending to one. No scale is asserted for the latter part beyond this lower bound.

## 1. Exact finite successor-cylinder formula

Consider any finite list \(\mathcal C\) of prescribed transitions \(e\mapsto f\), where the endpoint of \(e\) is the initial point of \(f\). If the constraints fail to be a partial bijection (two different images or inverse images), they have probability zero. If they contain a closed successor orbit of a proper subset of the arcs, again the event is impossible. In applying the formula below the constraints are acyclic on arc labels. Thus they break the arc set into disjoint directed chains, including singleton unconstrained arcs. Replace each such chain by a labelled macroarc joining its initial point and endpoint. Internal contracted vertices may become isolated; remove them from the active graph \(G_{\mathcal C}\). Macroarcs may be loops or parallel edges, with labels distinguishing them.

Cyclic tours satisfying \(\mathcal C\) are in bijection with cyclic Euler tours of \(G_{\mathcal C}\), since contracting and expanding the prescribed chains are inverse operations on cyclic arc lists. Write \(d_v\) for the original outdegree and \(s_v\) for the number of prescribed transitions at \(v\). The new outdegree is \(d_v-s_v\), and the macrograph is balanced. The [BEST formula](https://www.stat.berkeley.edu/~aldous/Papers/aldous_eulerian.pdf#page=1), counting cycles of distinct labelled arcs by first fixing one arc at the start, now gives
\[
 \mathbb P(\mathcal C)
 =\frac{\tau(G_{\mathcal C})}{\tau(G)}
 \prod_v F(d_v,s_v),\quad
 F(D,s)=
 \begin{cases}
 (D-s-1)!/(D-1)!,&0\le s<D,\\
 1/(D-1)!,&s=D.
 \end{cases}
 \tag{1}
\]
Here \(\tau\) counts arborescences toward any active root, independent of the root for a balanced digraph. Disconnected active graphs give zero. The second case of \(F\) is just the omitted numerator at an isolated vertex. The formula includes an active singleton with labelled loops, with arborescence count one.

To express the tree-count quotient, use the out-Laplacian \(L=\sum_{u\to v}\mathbf e_u(\mathbf e_u-\mathbf e_v)^{\mathsf T}\), treating loops as zero. Contracting the adjacent arcs \(u\to v\to w\) into one \(u\to w\) adds the rank-one term
\[
 (\mathbf e_u-\mathbf e_v)(\mathbf e_v-\mathbf e_w)^{\mathsf T}.
 \tag{2}
\]
Contract each chain successively; the endpoints in (2) are the actual endpoints of the two arcs at that stage. To retain the original vertex space, attach every now-isolated vertex to a single active vertex by a pair of opposite unit arcs. A new leaf must use its unique outgoing arc in an arborescence toward the chosen active root, so this padding changes no tree count on the active graph. It adds one rank-one term \((\mathbf e_v-\mathbf e_z)(\mathbf e_v-\mathbf e_z)^{\mathsf T}\) per leaf and remains valid in the disconnected case. Write the total perturbation \(\sum_{j=1}^k u_j v_j^{\mathsf T}\); all columns \(u_j,v_j\) have coordinate sum zero.

Let \(L^\dagger\) denote the original inverse on the zero-sum subspace, extended by zero on constants. On that subspace the Laplacian determinant of a balanced digraph with \(n\) vertices is \(n\) times its common arborescence count, by the directed matrix-tree formula (equivalently, add the constant projection and expand its determinant by cofactors). Hence
\[
 \frac{\tau(G_{\mathcal C})}{\tau(G)}
 =\det\!\left[\delta_{ij}+v_i^{\mathsf T} L^\dagger u_j\right]_{1\le i,j\le k}.
 \tag{3}
\]
This uses the identity \(\det(I+AB)=\det(I+BA)\) on the zero-sum subspace. It does not assert that incompatible choices of successors are determinantal without the contraction and chain restrictions of (1).

## 2. Microscopic torus limit

Any fixed cylinder of local successor conditions lives in a fixed labelled region of \(\mathbb Z^d\), embedded without collisions in the tori for large \(N\). In the contraction and padding, the endpoints in (2) and the padding vertex can all be chosen fixed in this embedding; for padding take any vertex outside the touched region. The factorial ratio in (1) is eventually constant.

For fixed integer shifts \(a,b,c,e\), evaluate \(v^{\mathsf T}L_N^\dagger u\) for \(u=\mathbf e_a-\mathbf e_b\), \(v=\mathbf e_c-\mathbf e_e\) by the characters of the torus. It converges to
\[
 \int_{[-\pi,\pi]^d}
   \frac{(e^{-\mathrm i c\cdot\theta}-e^{-\mathrm i e\cdot\theta})
         (e^{\mathrm i a\cdot\theta}-e^{\mathrm i b\cdot\theta})}
        {2d-2\sum_{h=1}^d\cos\theta_h}\,\frac{d\theta}{(2\pi)^d}.
 \tag{4}
\]
Indeed the finite expression is its character-grid Riemann sum omitting the zero frequency, possibly with all signs simultaneously reversed according to Fourier convention (the integral is real). The two dipole numerators vanish at least linearly at the origin; the denominator vanishes quadratically, so the integrand is bounded and continuous except possibly at a set of measure zero. This proves convergence in every \(d\ge1\), without needing the point Green function to be finite.

Equations (1), (3) and (4) give consistent limits of all finite successor-cylinder probabilities, hence a probability measure on the countable product of the per-vertex finite permutation spaces. In this limiting measure there is almost surely no finite successor orbit: each fixed finite closed successor chain has probability zero, and there are countably many. The length of an excursion from one root outgoing arc, censored above \(K\), is a function of finitely many successor bijections in the \(K\)-neighborhood. The same holds jointly for all root outgoing arcs. Thus the local weak convergence gives the claimed joint convergence on the compactified integer lengths. At least one limiting root excursion is infinite, since if all returned, the successor restriction would permute a finite closed union of trajectories and produce a finite orbit. From convergence at every fixed cutoff followed by a diagonal choice, one can take \(\omega_N\to\infty\) sufficiently slowly so that the number shorter than \(\omega_N\) converges in law to the number of finite limiting excursions. This is not a bound on the lengths of the diverging excursions; it does not justify arbitrary growing cutoffs or the no-mesoscopic conclusion of Aldous–Yu Conjecture 0.1.

For example, on the torus the number of length-two excursions has limiting mean \((2d-2)/(2d-1)\) by the next section and edge transitivity, rather than the mean 1 from \(2d\) independent first-return samples of simple random walk. The original problem's small-scale walk analogy explicitly did not require an identical microscopic distribution.

## 3. Exact length-two law and the cube

For a simple \(D\)-regular graph, \(D\ge2\), and a set \(S\) of root incident undirected edges, requiring all of them to give length-two excursions is prescribing one successor transition at the corresponding distinct neighbors of the root. Contracting removes both directed arcs of each \(S\) edge and adds a labelled loop at the root for each such contraction. The now-undirected tree quotient in (1) equals the probability that a uniform spanning tree \(T\) avoids \(S\), and the factorial ratio is \((D-1)^{-|S|}\). Thus
\[
 \mathbb P(\text{all }S\text{ give length-two excursions})
  =(D-1)^{-|S|}\,\mathbb P(T\cap S=\varnothing).
 \tag{5}
\]
These inclusion probabilities identify the stated exact thinning law on the finite root edge set, including when deletion disconnects the graph. On the edge-transitive torus of side \(N\ge3\), the tree edge marginal is \((N^d-1)/(dN^d)\), since the tree has \(N^d-1\) edges. Formula (5) yields the mean asserted in Section 2.

If \(D\to\infty\) in vertex-transitive graphs, the expected number of root edges in \(T\) is \(2(1-1/n)\le2\) by counting degrees in the uniform spanning tree. For a uniformly chosen \(k\)-subset \(S\) of root edges, independently of \(T\), the probability of any intersection is at most \(2k/D\). Hence for each fixed \(k\), the \(k\)-th factorial moment of the length-two count is
\[
 \frac{(D)_k}{(D-1)^k}(1+O(k/D))\to1 .
\]
The falling-factorial notation is used here. These moments, for all fixed \(k\), imply Poisson(1) convergence by the method of moments (ordinary moments are their finite linear combinations, and Poisson is moment-determinate).

It remains to rule out the next interval of lengths in the cube. Fix a candidate closed arc trail of length \(\ell\) starting and returning to \(o\), with no intermediate visit to \(o\). A trail that repeats a directed arc cannot be an excursion. Contracting its consecutive transitions replaces its arcs by one root loop. The arborescence count of the active graph is at most \(\tau(G)\), even if some interior vertices become isolated: any active arborescence toward the root can be extended to one of \(G\) by a fixed oriented forest from the eliminated vertices to the active set, using e.g. shortest paths toward that set in the original graph. This injection uses no macroarcs except the ignored root loop. The only required transitions are at the \(\ell-1\) interior time positions. For \(0\le s\le D\),
\[
 F(D,s)\le(C/D)^s
\]
with an absolute \(C=4e\). For \(s<D\), the reciprocal is a product of the largest \(s\) numbers in \(1,\ldots,D-1\), whose geometric mean is at least \(((D-1)!)^{1/(D-1)}\ge D/(2e)\). For \(s=D\), the same bound on \((D-1)!\) gives \((D/(2e))^{D-1}\ge(D/(4e))^D\). Thus the probability of any specified length-\(\ell\) candidate excursion is at most \((C/D)^{\ell-1}\).

In the \(D\)-cube there are no odd closed walks. Write \(\ell=2k\). A returning walk's coordinate word pairs its positions into equal-coordinate pairs; enumeration of all pairings and coordinate choices bounds the number of such words by \((2k-1)!!D^k\le(2k)^kD^k\). This upper bound may include invalid excursions, harmless for a union bound. For fixed absolute \(c>0\) small enough that \(c C^2<1/8\),
\[
 \mathbb P(\exists\text{ root excursion with length in }[4,cD])
 \le \frac{D}{C}\sum_{k=2}^{\lfloor cD/2\rfloor}
               (2 C^2 k/D)^k=o(1).
\]
For example, truncate the sum at \(k=\lceil 3\log D\rceil\): the lower part is \(O((\log D)^2/D)\) by comparison with a geometric series starting at \(k=2\); the upper part is \(O(D 8^{-3\log D})\). Poisson convergence and bipartiteness now prove the stated shortest-excursion conclusions.
