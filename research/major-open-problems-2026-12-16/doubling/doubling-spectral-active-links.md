# A local spectral condition forcing the active-incidence structure

Proof-checked addendum to the [claw-free sphere proof](doubling-claw-free.md), 17 December 2026. Independent of the Acharya–Jiang classification. Here the spectral threshold is **local**, with neither a lower bound on the global spectrum nor an exclusion of all induced claws required.

Let \(G\) be a connected simple graph, finite or infinite, with maximum degree \(D\ge2\) and nonnegative Ollivier curvature on every edge for simple random walk with any one fixed idleness \(\alpha\in[0,1)\). Put
\[
 m=50,\qquad \lambda=8/\sqrt{15}=2.06559\ldots,\qquad N=D(2D+3).
\]

**Theorem.** Suppose the unnormalized adjacency matrix of every induced subgraph consisting of a geodesic of length \(2m\) and at most two extra vertices **within distance two of the geodesic midpoint** has least eigenvalue at least \(-\lambda\). Then
\[
                    |S(o,r)|\le D^{N+2m+1}
\]
at every center and radius. In particular \(G\) has linear upper growth and uniform counting doubling. It is enough that every induced ball of radius \(m\) satisfy this lower bound: the only extra vertices tested are within two steps of the midpoint. A global adjacency lower bound on finitely supported vectors is also sufficient by zero extension.

## 1. A two-vertex spectral test

Consider a path \(v_{-m},\ldots,v_m\) geodesic in the ambient graph. We prove that any vertex \(y\) off this path adjacent to \(v_0\) either has degree one in the ambient graph or meets the path in exactly one pair of consecutive vertices.

Set
\[
 t=\sqrt{3/5},\qquad R=\sqrt{15}/2,\qquad
 L=(\lambda I+A_{\rm path})^{-1}.
\]
The inverse exists since \(\lambda>2\). For \(|j|\le3\),
\[
                 |L_{ij}-R(-t)^{|i-j|}|<1/1000 . \tag{1}
\]
Indeed \(\lambda=t+t^{-1}\), \(R=(t^{-1}-t)^{-1}\); applying \(\lambda I+A_{\rm path}\) to the proposed infinite-path column gives the \(j\)-th unit vector up to errors of size at most \(R t^{m-2}\) at the two ends. The \(\ell^\infty\) inverse norm is at most \(1/(\lambda-2)\), by the geometric series for the path adjacency. The resulting error is \(<2(4/5)^{48}/0.06<1/1000\).

For any extra vertex, the indices \(T\) of its neighbors on the path have diameter at most two if nonempty, by geodesicity. Write \(b_T\) for their indicator. The one-vertex Schur complement gives
\[
                b_T^TLb_T\le\lambda.
\]
When \(T\subset[-3,3]\), this forbids an opposite pair \(\{j,j+2\}\), since its left side is at least \(2R(1+t^2)-4/1000\); it also forbids a triple of consecutive sites, since their left side is at least
\[
                R(1+2(1-t)^2)-9/1000>\lambda .
\]
Here and below one may use \(0.774<t<0.775\), \(1.936<R<1.937\), \(2.065<\lambda<2.066\). Applied to \(y\), the only case to exclude is now \(T_y=\{0\}\) with some additional neighbor \(z\). This \(z\) must be off the path, and its path contacts \(T\) lie in \([-3,3]\), since \(z\) is within distance two of \(v_0\).

Eliminating the path in the induced subgraph with both extra vertices \(y,z\) gives a positive semidefinite matrix with diagonal entries
\[
 s_y=\lambda-L_{00}<0.131,\qquad s_z=\lambda-b_T^TLb_T\le\lambda
\]
and mixed entry \(1-\sum_{j\in T}L_{0j}\), because \(yz\) is an edge.

* If \(T\) is empty, the mixed entry is one, contradicting \(s_y s_z<0.131\lambda\).
* If \(T\) is a singleton, then also \(s_z<0.131\). The mixed entry has absolute value at least \(t^2R-1-1/1000>0.16\), by considering \(j=0\), odd \(j\), and \(j=\pm2\) in (1).
* If \(T\) consists of consecutive sites, the sum of the two entries is at most \(R(1-t)+2/1000<0.44\). The mixed entry squared exceeds \(0.56^2>0.131\lambda\).

All remaining possibilities were already excluded. This proves the stated test. In particular, no assertion that a pendant alone violates the spectral condition has been used.

## 2. Why this suffices for the claw-free argument

Fix \(o\) and an integer \(r>2m+1\) with nonempty sphere. Write \(A_i\) for the level-\(i\) vertices on some geodesic from \(o\) to level \(r\); call these vertices active. As in the companion proof, all parents of any active vertex are active. Every active vertex in an interior level has an active parent and an active child.

For \(m\le i\le r-m\), an active \(x\in A_i\), and **any** active parent \(p\) and active child \(c\) of \(x\), there is a length-\(r\) rooted geodesic containing \(p,x,c\) consecutively: concatenate a rooted path to \(p\) with these two steps and an active continuation from \(c\). Any other active neighbor \(u\) of \(x\) is off this geodesic and has degree at least two (its level is strictly between \(0,r\)). Apply §1 to the length-\(2m\) segment centered at \(x\). We obtain the stronger local statement
\[
       u\text{ is adjacent to exactly one of }p,c. \tag{2}
\]
In particular all active parents of \(x\) form a clique, as do all active children. For an active same-level neighbor \(u\) of \(x\), varying \(p,c\) independently shows it sees either all active parents of \(x\) and none of its active children, or conversely. By symmetry between \(x,u\), if they share a parent they have identical parent sets, and if they share a child they have identical active child sets.

For \(m\le i\le r-m-1\), take the components \(\mathcal J_i\) of the bipartite link from \(A_i\) to \(A_{i+1}\). Every component is complete bipartite, with each of its two sides a clique in \(G\). Indeed, two lower vertices sharing a child are adjacent by the child’s parent-clique assertion and hence have identical child sets, and dually on the upper side. Thus each side has size at most \(D\). At every intermediate active level \(m+1\le i\le r-m-1\), write \(I(v),O(v)\) for the link components before and after \(v\). Adjacent active vertices at the same level share one of these labels by (2).

Make arcs from \(I(v)\) to \(O(v)\), suppressing duplicates. Every directed component path \(J_m,\ldots,J_{r-m-1}\) lifts to an active increasing path by choosing any representative \(v_i\) for each arc \(J_{i-1}\to J_i\), since the link between successive choices is complete bipartite. All such paths extend to rooted length-\(r\) geodesics.

Use now §§1,4 of the companion claw-free proof, which only need these local properties. In brief, the height \(h(v)=d(o,v)-\tfrac12 1_{\{v\text{ inactive}\}}\) is 1-Lipschitz by heredity. Along each lifted path the drift \(Qh-h\) is nonincreasing, with at most \(N-1\) strict steps since all increments are half-integral and degrees at most \(D\). Every flat step \(v_i\to v_{i+1}\), \(m+1\le i\le r-m-2\), transports active sites to active sites at distance equal to their height increase. The source/target argument of §4 gives
\[
                 \operatorname{Out}(J_{i-1})=\operatorname{In}(J_{i+1}).
\]
In that argument the only same-level inference is that adjacent active sites at levels \(i,i+1\) share an incoming or outgoing label; both levels fall in the range above, and the clique sides supply the needed positive-mass neighbors.

Consequently the ratio of reverse to forward uniform-arc path masses is
\[
 \frac{|\operatorname{Out}(J_{r-m-2})|}{|\operatorname{In}(J_{m+1})|}
 \prod_{i=m+1}^{r-m-2}
 \frac{|\operatorname{Out}(J_{i-1})|}{|\operatorname{In}(J_{i+1})|}
 \le D^N.
\]
Summing with unit mass at each starting component in either orientation gives \(|\mathcal J_{r-m-1}|\le D^N|\mathcal J_m|\le D^{N+m}\). Each terminal component has at most \(D\) right-side vertices and then at most \(D^m\) descendants in \(A_r\) per such vertex. This proves the bound, trivial for \(r\le2m+1\) by degree. The usual real-radius estimate \(1+W(2\lfloor s\rfloor+1)\le2W(\lfloor s\rfloor+1)\) with \(W=D^{N+2m+1}\) gives counting doubling unless the inner ball already exhausts the graph, in which case it is immediate.

## 3. A strict infinite stress example

The local condition is compatible with an induced \(K_{1,5}\), an adjacency lower edge at most \(-\sqrt 5\), and **no clique separator**. In particular it is not subsumed by claw-freeness, the global spectral threshold, or being a bounded star-satellite attachment to a line graph.

Take a root graph \(H\) on layers \(B_i\), \(i=0,1,2,\ldots\), each of size four, with complete joins of consecutive layers and no other edges. Begin with \(L(H)\). At each \(x\in B_0\) take four vertices \(p_{x,k}\), \(1\le k\le4\), initially independent, each joined to the four line vertices incident to \(x\). Pair the four roots of \(B_0\) into two disjoint pairs. For each pair \(x,x'\) and each \(k\), add the edge \(p_{x,k}p_{x',k}\). There are no more edges. Call these added vertices satellites for this example; their matching across different stars is **not** an allowed step in the single-star attachment theorem.

The line vertices have degree 14, the satellites degree five. For \(x\in B_0,y\in B_1,z\in B_2\), the vertex \(xy\) together with the four satellites at \(x\) and \(yz\) induces \(K_{1,5}\). Thus there is a claw and the adjacency quadratic form fails the global bound, as the star has least eigenvalue \(-\sqrt 5\).

**Geodesic tests.** Give a line between \(B_i,B_{i+1}\) index \(i\), and all satellites index \(-1\). Each step changes index by at most one. Two vertices of indices \(i<j\) with \(j-i\ge2\) are at distance exactly \(j-i\): join the upper endpoint of the earlier line to the lower endpoint of the later one through consecutive root layers, or start from the root \(x\) for a satellite at \(x\). This chooses one line at each intervening index, possible by the complete joins. Vertices of equal or successive indices are at distance at most five via any line of index two more than the larger index. Thus every length-100 geodesic is strictly monotone in index and has midpoint index at least 49. Extra vertices within two of the midpoint must be core vertices, and the entire test has at most one satellite, necessarily at a geodesic endpoint. The induced graph on any set of core vertices plus at most one satellite is an ordinary line graph: keep the selected root edges and realize that satellite by a pendant edge at its root. Its adjacency plus \(2I\) is a Gram matrix, using the sum of the two standard unit vectors at each edge's endpoints. Hence every required test holds with \(-2\).

**No clique separator.** The core members of any clique lie in one root star, because \(H\) is triangle-free. Deleting them leaves the remaining core connected: deleting the entire corresponding root still leaves a connected graph of nonempty layers, and any remaining edge at the deleted root shares its other endpoint with that graph. A surviving satellite is joined to this core unless all four lines at its root \(x\) have been deleted. In that case the clique includes those four lines; its matched satellite at \(x'\) cannot be in the clique, nor can any line at \(x'\) since no such line meets all four deleted lines. The matched edge thus still leads to the core. This proves the claim. A bounded star-satellite representation of this infinite bounded-degree graph would have infinite core; the neighbors in the core of any attached component form a finite clique separating that component from the rest. With no attached components it would be a line graph, excluded by the claw.

**Half-lazy curvature.** Here are couplings in integer mass units.

* For adjacent line vertices use units \(1/28\). They have exactly six common neighbors at the shared star, counting the four satellites if the shared root is in \(B_0\). Cancel one unit at each common neighbor and center, and send thirteen from the first center to the second. There are seven exclusive neighbors each way. If the two nonshared root endpoints are at the same positive index, pair all seven corresponding lines through their identical other root neighbors, each at distance one. For nonshared endpoints both in \(B_0\) pair the three remaining lines through the other three roots of \(B_1\), each at distance one. For nonshared endpoints two levels apart use the three other middle-layer roots in the same way. In these last two cases pair the four remaining exclusive neighbors arbitrarily at distance at most three via the centers. Cost is at most \(13+3+12=28\).
* For matched satellites use units \(1/10\). Cancel one at each center and send four from the first to the second. Pair their four neighboring lines via the corresponding endpoints in \(B_1\). This costs \(4+4=8\).
* From a line \(e=xy\), \(x\in B_0\), to a satellite \(p=p_{x,k}\), use units \(1/140\). The line law has 70 at \(e\), five at each other line at \(x\), five at each satellite at \(x\), and five at each of the seven other lines at \(y\). The satellite law has 70 at \(p\), fourteen at each line at \(x\), and fourteen at the matched satellite \(p'=p_{x',k}\). Cancel fourteen at \(e\), five at each other line at \(x\), and five at \(p\). Send the remaining 56 at \(e\) to \(p\); send the fifteen at the other three satellites at \(x\) in equal shares to the three other lines at \(x\); send the five at \(x'y\) to \(p'\). This leaves thirty units at other lines at \(y\), to be sent to \(p\) (nine), the other lines at \(x\) (twelve total), and \(p'\) (nine). All these moves have length at most two via \(e\) or \(x'y\). The cost is at most \(56+15+5+60=136\).

These exhaust all edge classes. Thus the example satisfies nonnegative curvature and the stated local spectral condition, not a global adjacency lower bound of \(-8/\sqrt{15}\).


## Prior scope

[Acharya–Jiang](https://arxiv.org/abs/2404.13136) and [Jiang–Polyanskii](https://arxiv.org/abs/2111.10366) give structural results for global least adjacency eigenvalues, not the local geodesic test above. The matched-star example meets the local condition but lies outside the global regime and the single-star attachment class. [Bai–Cheng](https://arxiv.org/abs/2612.20944) establish doubling with finitely many triangles; the example has infinitely many. The local statement is complementary to those results; priority is provisional.
