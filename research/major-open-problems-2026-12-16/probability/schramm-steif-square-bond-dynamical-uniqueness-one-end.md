# All-time uniqueness and one-endedness in square-bond dynamical percolation

**Research draft, 19 December 2026.** In stationary critical nearest-neighbor bond dynamical percolation on \(\mathbb Z^2\), almost surely, **at every time**, there is at most one infinite primal open cluster, and if present it has one end. The same holds for the closed-dual graph, on the same full-probability event. Equivalently, for either graph, deleting any finite set of vertices leaves at most one infinite component, simultaneously for all times and finite sets.

This strengthens the square-lattice assertion of [Schramm–Steif (2010), Theorem 1.11, printed p.624](https://annals.math.princeton.edu/wp-content/uploads/annals-v171-n2-p01-p.pdf#page=8) from “three or more” to “two or more,” with the additional one-end conclusion. Their Theorem 1.10 already proves uniqueness on the triangular site lattice. [Garban–Pete–Schramm (2010), Theorem 1.5](https://projecteuclid.org/journals/acta-mathematica/volume-205/issue-1/The-Fourier-spectrum-of-critical-percolation/10.1007/s11511-010-0051-x.pdf#page=9) already proves that exceptional percolating times exist for square bonds. This statement does not exclude simultaneous primal and dual percolation. The mask recursion below explicitly adapts the small-clock case of [Garban–Pete–Schramm (2018), Lemma 8.4](https://arxiv.org/pdf/1305.5526#page=47), which is stated for triangular sites; the new square-bond conclusion uses only square-bond static inequalities and the primal-dual pivotal geometry. No exponent value or conformal invariance on the square lattice is needed.

## 1. Static estimates and a primal-dual pivotal fact

Write \(A_4(z;r,R)\) for four disjoint crossings of the sup-norm annulus about \(z\), with primal-open and dual-closed type cyclically alternating. The dual witness consists of edges crossing closed primal bonds. Use the usual adjacent lattice-boundary convention, with absolute lattice buffers at a primal/dual boundary. Write \(\alpha(r,R)=\mathbb P_{1/2}(A_4(0;r,R))\), and \(\alpha_4(R)\) for the corresponding fixed microscopic-inner-radius probability. Such choices of microscopic radius and bounded changes of center do not change these quantities up to constants. We use:
\[
 \begin{split}
 \alpha(r,R)&\asymp\alpha(r,s)\alpha(s,R)\quad(r\le s\le R),\\
 \alpha(r,R)&\ge c(r/R)^{2-\zeta},\\
 \alpha_4(R)&\le C R^{-1-\xi},
 \end{split} \tag{1}
\]
for some \(c,C,\zeta,\xi>0\) and radii above a fixed lattice constant. The first is [Schramm–Steif, Proposition A.1](https://annals.math.princeton.edu/wp-content/uploads/annals-v171-n2-p01-p.pdf#page=45) expressly for alternating square-bond arms as well. The second follows from the universal five-arm lower bound and Reimer (split a fifth arm from four alternating arms and use the polynomial one-arm upper bound); it is recorded for square bonds, for example, in the proof of [Damron–Sapozhnikov–Vágvölgyi, Eq. (43)](https://projecteuclid.org/journals/annals-of-probability/volume-37/issue-6/Relations-between-invasion-percolation-and-critical-percolation-in-two-dimensions/10.1214/09-AOP462.pdf#page=26). The third is [Garban–Steif, Proposition VIII.8](https://www.claymath.org/wp-content/uploads/2022/03/cmip015c.pdf#page=125), whose \(Z^2\) case is critical square-bond percolation. It may also be read as a strict polynomial influence-square estimate on a macroscopic box crossing.

We spell out the local fact in the bond model. If \(e\) is pivotal for \(A_4(z;r,R)\), and a square of radius \(d\) about its midpoint lies strictly in the annular interior with a lattice buffer, then the four alternating arms occur from the vicinity of \(e\) to distance \(d-O(1)\). Their witnesses can exclude \(e\) and \(e^*\). To see this, suppose \(e\) is open in the state with four arms (the opposite case exchanges the primal and dual). Any favorable witness must use \(e\), in one of its two primal arms. Its two primal fragments from the two endpoints of \(e\) both leave the local square. If the endpoints were joined after deleting \(e\) by a primal-open path inside the local square, this would replace the missing edge, with loop erasure as needed. The unchanged dual arms separate the annulus into sectors, and this reconnecting path cannot cross them. Thus it stays in its own sector and cannot interfere with the other primal arm; the replacement would contradict pivotality.

The endpoints therefore belong to distinct open components of the local square with \(e\) closed, and each touches its boundary along its original fragment. In the planar dual of this square, use the primal edge boundary of the component of one endpoint. Its dual edge set is even-degree (around each primal face, membership in the component changes an even number of times), and so has a simple dual cycle containing \(e^*\), with the usual single exterior dual vertex. A cycle through \(e^*\) avoiding the exterior vertex is entirely inside the square and separates the two endpoints, since it crosses the segment \(e\) exactly once. It would trap one endpoint away from the boundary, contrary to its open fragment. Thus the cycle uses the exterior vertex. Its two sides from \(e^*\), cut just before reaching that vertex, are disjoint closed-dual arms to the local boundary. Together with the two primal fragments these supply the required four arms, in alternating order about \(e\). Trimming constant boundary strips handles either dual choice of the local square. Restricting these arms to a fixed microscopic inner radius excludes \(e\) from the event.

## 2. Arbitrary masks on one short time window

Fix sufficiently large microscopic \(L_0\) and write \(L_i=2^iL_0\). Begin with a critical iid bond configuration \(\omega\) and mark every bond independently with probability \(s\), independently of \(\omega\); call the marked set \(X\). Let \(W_z(i,j)\) be the event that at least one configuration agreeing with \(\omega\) off \(X\) satisfies \(A_4(z;L_i,L_j)\). Put \(b_{ij}=\sup_z\mathbb P(W_z(i,j))\), with the harmless convention \(b_{ij}=1\) for \(j\le i\). The supremum over all plane centers accommodates bond midpoints and lattice offsets.

We claim that for \(R=L_J\),
\[
 s\le \frac{c_*}{R^2\alpha_4(R)}
 \quad\Longrightarrow\quad
 b_{ij}\le C_* \alpha(L_i,L_j)\quad(0\le i<j\le J), \tag{2}
\]
with absolute constants \(c_*,C_*>0\) and \(\alpha(L_i,L_i)=1\). This is the square-bond implementation of the small-parameter GPS recursion.

For \(j-i\) at most a fixed constant the claim follows from the fixed-ratio RSW/arm-separation lower bound. Otherwise, separate the event that the **unmarked initial configuration** already has the four arms in \([L_{i+1},L_{j-1}]\). Its probability is at most \(C_0\alpha(L_i,L_j)\). If that compressed event fails, but a marked modification produces the four arms in \([L_i,L_j]\), fix one successful modification (the relevant edge set is finite). First apply all its changes outside the compressed annulus; the compressed event still fails, hence the full event still fails. Now apply the remaining changes one at a time. The first successful state has a pivotal marked bond \(e\) in some middle dyadic band \([L_n,L_{n+1}]\), \(i+1\le n\le j-2\).

Let \(x\) be the midpoint of \(e\). By the local fact in §1, some permitted configuration has four arms in the local annulus about \(x\) from \(L_0\) to \(L_{n-2}\), when \(n\) is large enough; for bounded \(n\) use the trivial event. The local ball of radius \(L_{n-2}=L_n/4\) fits between the radii \(L_{n-1}\) and \(L_{n+2}\) about \(z\), with room for lattice buffers. Also, by restricting the full successful witnesses, \(W_z(i,n-1)\) and \(W_z(n+2,j)\) occur. The three tests have disjoint supporting bond sets and none tests the mark of \(e\): the local annulus starts away from \(e\), the two far tests are separate by the dyadic gaps. Their probabilities therefore multiply with \(\mathbb P(e\in X)=s\). Counting \(O(L_n^2)\) possible pivotal bonds in the band gives
\[
 b_{ij}\le C_0\alpha(L_i,L_j)
       + C_0 s\sum_{n=i+1}^{j-2} L_n^2 b_{0,n-2} b_{i,n-1} b_{n+2,j}. \tag{3}
\]
The inner and outer restrictions use the same permission to choose any modification, not a purported independent choice of the successful modification. Independence is only of inputs in disjoint supports. A bounded shift of a boundary radius is absorbed by the dyadic buffers and the fixed-ratio constants.

Induct first on \(j\), then for fixed \(j\) in decreasing \(i\), so all three factors are covered. Quasi-multiplicativity in (1), with the bounded dyadic gaps filled using fixed-ratio bounds, and the fixed \(L_0\), show the second term is at most
\[
 C s C_*^3\,\alpha(L_i,L_j)\sum_{n\le j}L_n^2\alpha_4(L_n).
\]
The strict lower ratio in (1) gives
\[
 \sum_{n\le J}L_n^2\alpha_4(L_n)\le C R^2\alpha_4(R),
\]
since the \(n\)th term relative to \(R^2\alpha_4(R)\) is at most \(C(L_n/R)^\zeta\). Fix \(C_*\) greater than twice the initial-term constant and the base-case constants, and then choose \(c_*\) small enough to absorb the second term. This proves (2). In particular no near-critical two-parameter comparison or information about a dynamic arm exponent is needed.

## 3. No time has four alternating arms to infinity

Use the rate-one refresh convention, with each fresh bond an independent fair bit. For each fixed deterministic interval of length \(\Delta=c_*/(R^2\alpha_4(R))\), the starting configuration is critical iid, and the bonds whose clocks ring during the interval form an independent mask of probability \(s=1-e^{-\Delta}\le\Delta\). Every configuration during the interval agrees with the starting one off this mask. Consequently for fixed dyadic \(r=L_i\), any finite \(T\), and \(R=L_J>r\), (2) and a union over consecutive deterministic intervals covering \([0,T]\) give
\[
 \mathbb P\{\exists t\in[0,T]: A_4(0;r,R)\text{ at }t\}
 \le C\bigl(1+T R^2\alpha_4(R)\bigr)\alpha(r,R). \tag{4}
\]
The interval events need not be independent. All configurations on a finite annulus during each interval are included, including those just before or after actual updates. A different fixed common flip-rate convention changes only constants. Since \(r\) is fixed, \(\alpha(r,R)\le C_r\alpha_4(R)\); by (1), both terms in (4) tend to zero. A countable union in integer \(T\) and dyadic \(r\) excludes, almost surely, any time with these four arms to all large radii for any such \(r\). Stationarity gives the same on every bounded interval if the process is defined for negative times as well.

Suppose two infinite primal components survive outside a finite set \(F\) at some time; \(F\) may be empty. Take one self-avoiding infinite open ray in each, and a fixed dyadic inner box containing \(F\) and their start points. In each larger annulus the ray portions after their inner exits give two disjoint open radial crossings. In each of the two sectors between them there can be no primal open connection from one ray to the other, since the sector lies outside \(F\). For an explicit planar duality argument, trim the rays to proper crosscuts and label sector vertices by whether they are joined by open paths to the first ray. The second ray has the opposite label. The cut between the labels has even dual degree at internal faces, does not cross the open side walls, and has odd degree at the contracted inner and outer dual boundary vertices by telescoping the labels along their primal boundary arcs. A dual path therefore joins these two boundary vertices. Removing the contracted boundary vertices gives the required dual crossing across the trimmed sector. These are **actual** closed dual bonds: the open wall rays cannot be crossed by closed dual bonds, and a fixed lattice buffer at the radial boundaries leaves the paths genuine and in their two disjoint sectors. Thus one obtains four alternating arms in every sufficiently large annulus (enlarging the fixed dyadic inner radius or shrinking the outer one by a fixed factor absorbs the buffers). This contradicts the preceding exclusion. By primal-dual symmetry the same holds for the closed-dual graph, simultaneously almost surely. Therefore if an infinite cluster exists it is unique and, after removal of every finite subset, has just one infinite component: it has one end.