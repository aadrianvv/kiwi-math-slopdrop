# Star satellites and a spectral corollary of bounded spheres for line graphs

Proof-checked addendum to the [all-line-graphs theorem](doubling-line-graphs-all.md), 17 December 2026. The geometric proof here uses that note's calibrated height argument; the finite spectral classification is an external input. These are consequences of the line-graph method rather than separate solutions of general Hutchcroft–Münch.

## 1. Geometric scope

Start from a simple connected graph \(H\) with at least one edge and take the induced core \(L(H)\). Add any family of disjoint connected satellite graphs with at most \(s\ge1\) vertices **per component**. Assign each such component to one vertex \(x\) of \(H\), joining it by one or more edges to the line vertices corresponding to edges incident to \(x\). The attachment may be partial: an individual satellite vertex need not be joined to all of those edges, or directly to any of them. Do not allow other edges. Write \(G\) for this graph. Assume \(G\) has maximum degree at most \(D\ge2\) and nonnegative Ollivier curvature for its half-lazy simple walk.

Then the line-graph sphere bound continues to hold, with constants depending only on \(D,s\). In particular put
\[
 W=(D+1)^{D(2D+3)},\quad C_D(s)=1+D+\cdots+D^s.
\]
Every \(G\)-sphere has size at most
\[
 U(D,s)=(4s+1)\,2(D+1)W C_D(s). \tag{1}
\]
The same bound at one root \(o\) and integer radius \(r\) holds if just the **induced ball** \(B_G(o,r+3s+4)\) admits such a representation. In this local form curvature is assumed on the ambient graph, **not** on the induced ball. The representation may depend on \(o,r\).

**Proof.** Denote the represented graph (whole graph or induced ball) by \(J\). Root \(H\) at any vertex \(z\), let \(l\) denote its distances, assign line vertices \(h(xy)=(l(x)+l(y)+1)/2\), and assign each satellite at \(x\) the constant height \(l(x)+1/2\). This is 1-Lipschitz on \(J\): along an attachment the difference is at most \(1/2\). All satellite heights are half-integral and not integral. Moreover \(L(H)\) is isometric in \(J\): every detour through a component enters and exits at core vertices in the same star, hence at equal or adjacent vertices.

Exactly as in the line-graph argument, consecutive outward radial edges of a rooted \(H\)-geodesic are adjacent line vertices with unit height rise. The drift \(\delta=Qh-h\) cannot increase across such an edge. When it stays equal, every positive-mass transported pair must realize its distance in height rise. A radial edge, of integral height, therefore still has only radial partners. The radial source and target lists of §1 of the companion have not changed, and the distances between entries are line distances. Thus for a flat comparison along \(z',y,x\) in three successive \(H\)-layers the forward neighbors of \(z'\) equal the parent set of \(x\). In the local form this applies provided the line endpoints have at least four steps of room to the boundary of the represented ball. Indeed the two half-lazy laws and all shortest paths between paired support points can be taken within that ball: they have length at most three and start within one of the centers. Therefore even if \(h\) does not control distances for remote parts of the induced ball in the ambient graph, it suffices for this local coupling.

The line degrees in \(G\) used in these comparisons are at most \(D\), so the possible radial-edge drifts number at most \(\sum_{j=1}^D(4j+1)=D(2D+3)\) by the half-integer increments. Also \(\deg_H(x)\le D+1\) since the incident line edges form a clique. The forward/backward geodesic probability argument of the companion now gives \(H\)-sphere size at most \(W\) whenever the radial edge comparisons used in reaching that sphere enjoy the stated room. The case when \(J\) is a single vertex is immediate.

Choose a core vertex \(e_0=xy\) within \(s\) of \(o\), possible by connectivity of each component and its size bound. For either root \(x\) or \(y\), each radial edge of an \(H\)-geodesic of length at most \(r+2s-1\) lies within line distance \(r+2s-1\) of \(e_0\), hence within ambient distance \(r+3s-1\) of \(o\). Thus all needed comparisons have room. Consequently for \(1\le j\le r+2s\), the core sphere of radius \(j\) at \(e_0\) has size at most \(2(D+1)W\), using the two endpoint-rooted \(H\)-spheres of radius \(j-1\). The bound also covers \(j=0\).

For each vertex of \(S_G(o,r)\) choose a core vertex within \(s\) in the represented graph. Its line distance \(j\) from \(e_0\) lies in \([r-2s,r+2s]\). For the upper bound use an ambient geodesic from \(o\) to the original vertex, which lies in the represented ball, together with the two connecting paths and core isometry. For the lower bound use the resulting core path as an ambient path. There are at most \(4s+1\) possible integers \(j\), and each chosen core vertex accounts for at most \(C_D(s)\) original vertices. This proves (1).

## 2. Least adjacency spectrum down to the first accumulation threshold

Let \(\rho>1\) be the real root of \(u^3-u-1=0\), and put
\[
 \lambda_*=\sqrt\rho+1/\sqrt\rho=2.019800887\ldots .
\]
Let \(G\) be a connected simple graph, finite or infinite, of maximum degree \(\le D\), with nonnegative half-lazy Ollivier curvature. Suppose its **unnormalized adjacency** matrix satisfies
\[
 \langle v,A_Gv\rangle\ge-\lambda_*\|v\|_2^2
 \quad\text{for every finitely supported real vector }v .
\]
Then every sphere of \(G\) is bounded by a constant depending only on \(D\), so \(G\) has at most linear volume growth and uniform doubling. This is only a sufficient spectral condition.

**Finite inputs.** Use [Acharya–Jiang, *Beyond the classification theorem of Cameron, Goethals, Seidel, and Shult*](https://doi.org/10.1017/S0963548325100278), Introduction, Definition 2.1 and Corollary 1.7. Their introduction recalls the classical Cameron–Goethals–Seidel–Shult classification: any finite connected graph with least eigenvalue at least \(-2\) is a generalized line graph or has at most 36 vertices. The equivalent petal definition in Definition 2.1 realizes a generalized line graph by starting from an ordinary line graph and attaching, at each root vertex \(x\), a cocktail-party graph (a complete graph minus a perfect matching) joined to all line vertices incident to \(x\). Indeed the two edges of a pendant double edge share both endpoints and are nonadjacent in the generalized line graph, whereas petals at the same vertex but from different pairs intersect in just that vertex. For a nonempty core, each such attached component has size at most \(D\) because its vertices are all neighbors of an incident line vertex. With empty core a connected such graph is a single cocktail-party graph of size at most \(D+2\) (or a trivial component). For the remaining interval \((-\lambda_*,-2)\), Acharya–Jiang's Corollary 1.7 states that a connected graph on at least 18 vertices has a leaf whose deletion leaves the line graph of a bipartite graph. This is just the partial-attachment case of §1 with one satellite.

The endpoint \(-\lambda_*\) cannot be an eigenvalue of any finite graph. Indeed \(\lambda_*^2=\rho^2+\rho+1\) since \(\rho^{-1}=\rho^2-1\). The cubic is irreducible over \(\mathbb Q\) by the rational-root test and has two nonreal conjugates \(\omega,\bar\omega\), with \(2\Re\omega=-\rho\). Thus \(\omega^2+\omega+1\) is a nonreal conjugate of \(\lambda_*^2\), having imaginary part \((1-\rho)\Im\omega\ne0\). All eigenvalues of the square of an integral symmetric matrix are totally real, because their minimal polynomials divide its characteristic polynomial.

**Passage to arbitrary graphs.** Increase \(D\) to at least 2. Each finite induced subgraph has the same lower bound on its least adjacency eigenvalue by zero extension, hence is strictly above \(-\lambda_*\) by the endpoint observation. For each ball \(J=B_G(o,r+3D+4)\) either \(|J|\le\max(36,D+2)\) or the classification above supplies a representation as in §1 with \(s=D\). No inference of nonnegative curvature for the induced ball, nor any infinite classification or compatible system of root representations, is required. Hence the sphere bound is \(\max(36,D+2,U(D,D))\). A connected graph with uniform sphere bound \(M\) has \(|B(o,R)|\le1+M\lfloor R\rfloor\) and, unless it is already exhausted, \(|B(o,R)|\ge1+\lfloor R\rfloor\), giving counting doubling constant at most \(2M\).


## 3. An infinite example beyond ordinary line graphs

Let \(H\) have layers \(A_i\) of two vertices each, indexed by \(i=0,1,\ldots\), with complete joins between consecutive layers and no other edges. At each \(x\in A_0\), add two nonadjacent satellites \(p_x,q_x\) to \(L(H)\), each adjacent exactly to the two line vertices incident to \(x\). The resulting \(G\) is connected. Its line vertices have degree six, including those incident to layer zero, and its satellites have degree two. There is an induced claw centered at \(xy\), with leaves \(p_x,q_x,yz\), for \(y\in A_1,z\in A_2\). Hence \(G\) is not an ordinary line graph: the neighbors of an ordinary line vertex are a union of two cliques. The spectral bound holds even with \(-2\) in place of \(-\lambda_*\): using orthonormal vectors \(e_x\) for root vertices and additional orthonormal vectors \(u_x\) for \(x\in A_0\), take \(e_x+e_y\) for a line vertex and \(e_x\pm u_x\) for the two satellites at \(x\). Their Gram matrix is \(2I+A_G\).

Here is a direct check of nonnegative half-lazy curvature, with masses in units of \(1/12\).

* For two adjacent core vertices, the shared star gives exactly two common neighbors (including the two satellites if the shared root is in \(A_0\)); there are no others, as \(H\) is triangle-free. Cancel one unit at each center and each common neighbor. Send five units from the first center to the second. Match the three remaining exclusive neighbors on each side as follows. If the two nonshared root endpoints are in the same level \(i\ge1\), their other root neighbors agree, so the three corresponding pairs of line vertices are adjacent. If they are both in \(A_0\), match their remaining incident lines using the other level-one vertex. If the nonshared endpoints are two levels apart, match their two lines to the other middle-level vertex. In both latter cases this gives one adjacent pair, and the two remaining pairs have distance at most three via the centers. The total cost in these units is at most \(5+1+3+3=12\).
* For a satellite \(p=p_x\) and line vertex \(e=xy\), let \(q=q_x\), let \(f\) be the other line at \(x\), and let \(g_1,g_2,g_3\) be the other lines at \(y\). The law at \(e\) has six units at \(e\) and one each at \(f,p,q,g_1,g_2,g_3\); the law at \(p\) has six units at \(p\) and three each at \(e,f\). Cancel three at \(e\), one at \(f\) and one at \(p\). Send three from \(e\) to \(p\), one from \(q\) to \(f\), one each from \(g_1,g_2\) to \(p\) and one from \(g_3\) to \(f\). The last three moves have length at most two via \(e\), giving total cost at most ten. This also treats \(q\) by symmetry.

This witness separates the hypothesis from the ordinary line graph case, not from every other sufficient criterion for doubling.
