# The Erdős–Lovász–Tihany conjecture for all square-free claw-free graphs

Research draft, 18 December 2026. Here square-free means no **induced** \(C_4\); claw-free means no induced \(K_{1,3}\).

**Theorem.** Let \(G\) be a finite simple square-free claw-free graph, with \(k=\chi(G)>\omega(G)\). For every \(2\le s\le \lfloor(k+1)/2\rfloor\), there is an \(s\)-clique \(K\) with \(\chi(G-K)\ge k-s+1\). In particular the [1968 Erdős–Lovász–Tihany conjecture](https://sciences.ucf.edu/math/zxsong/wp-content/uploads/sites/13/2022/02/Survey_V1.pdf#page=2) holds in this class for all \(s,t\ge2\) with \(s+t=k+1\); apply the clique assertion to the smaller side. No general claw-free claim.

[Song 2026, Thm. 1.4 and Lemmas 2.1–2.2](https://arxiv.org/html/2607.20376#S2) proves the square-free case with a bisimplicial vertex in each induced subgraph, in particular even-hole-free graphs; we use his local clique argument below. The broader structural analysis of square-free claw-free graphs comes from [Chudnovsky–Huang–Karthick–Kaufmann, 2019, Thm. 2](https://web.math.princeton.edu/~mchudnov/C4fork.pdf#page=9), including special icosahedral blowups; we give the short true-twin reduction needed in the remaining case rather than use that decomposition. The \(s=2\) conclusion for icosahedral thickenings is proved by [Chudnovsky–Fradkin–Plumettaz, Lemma 4.1](https://www.columbia.edu/~mp2761/ELT.pdf#page=8); our counting proof below is self-contained in the required case. [Longbrake–Tariq, 2026](https://doi.org/10.1016/j.disc.2025.114770) cover bounded-ratio ranges. Targeted primary and public research-code searches did not locate the full square-free claw-free result. Section 5 explicitly distinguishes the remaining scope.

## 1. Critical reduction and the bisimplicial case

An induced \(k\)-critical subgraph \(G'\) has the same chromatic number and still no \(k\)-clique. Any desired clique in \(G'\) is also one in \(G\), since \(G'-K\) is an induced subgraph of \(G-K\). We may therefore assume \(G\) is \(k\)-critical, in particular connected and of minimum degree at least \(k-1\). Write \(C(K)\) for the common neighborhood of a nonempty clique \(K\).

Suppose \(\chi(G-K)=k-|K|\). In any such optimal coloring of \(G-K\), every color class must meet \(C(K)\): a class no member of which is complete to \(K\) can be absorbed into the \(|K|\) colors on \(K\), assigning each of its independent vertices to a nonneighbor's color. Thus if \(C(K)\) is itself a clique, its vertices meeting those distinct color classes, together with \(K\), would give a \(k\)-clique. Hence such a \(K\) is Tihany.

A vertex is bisimplicial if its neighborhood is the union of two cliques. If we have such a vertex \(v\), write \(N(v)=A\sqcup B\) as disjoint cliques with \(|A|\ge |B|\). The sets \(N(a)\cap B\), for \(a\in A\), are nested, since two incomparable sets would give an induced 4-cycle on their two owners and witnesses. We have \(|A|\ge s-1\), so choose \(K\) consisting of \(v\) and \(s-1\) members of \(A\) including one with smallest \(B\)-neighborhood. Every member of \(C(K)\cap B\) is then complete to all of \(A\). Thus \(C(K)\) is a clique and the claim follows. These are exactly Song's local lemmas. Hereafter suppose no vertex is bisimplicial.

## 2. Normalizing every neighborhood by true twins

A triangle-free, induced-\(2K_2\)-free graph is either bipartite or is a stable-set blowup of \(C_5\) plus isolates. Indeed a shortest odd cycle is chordless, and a cycle of length at least seven contains an induced \(2K_2\); hence there is a \(C_5\). Any outside vertex has at most two neighbors on it by triangle-freeness, and cannot have exactly one (the edge to that neighbor and the opposite cycle edge give \(2K_2\)). A vertex with no cycle neighbor is isolated: if it is adjacent to a vertex with two cycle neighbors, use the cycle edge missing both neighbors, and if adjacent to a vertex with none, use any cycle edge. Each remaining vertex has the same two nonadjacent cycle neighbors as a unique cycle vertex; place it in that vertex's class. Two vertices in the same or nonconsecutive classes share a cycle neighbor and are nonadjacent by triangle-freeness. Consecutive classes must be complete to each other: for labels 0,1 in cyclic order, nonadjacent representatives of those two classes would make a forbidden \(2K_2\) with cycle vertices 4 and 2 respectively. This also works when either representative is itself a cycle vertex.

Apply this fact to the complement of \(G[N(v)]\), triangle-free by the claw condition and \(2K_2\)-free by the square condition. As \(v\) is not bisimplicial, \(G[N(v)]\) consists of a clique \(U\) complete to a clique blowup \(A_0,\dots,A_4\) of a 5-cycle, relabeling the self-complementary cycle as needed. The five classes are nonempty.

For \(z\notin N[v]\), its neighbors in \(N(v)\) form a clique, since two nonadjacent ones and \(z,v\) give an induced square. Such a \(z\) cannot touch \(U\): at a touched vertex in \(U\), the neighbors of \(z\) on a representative 5-cycle form a clique, and the nonneighbors must also form a clique to avoid a claw centered at that touched vertex. A 5-cycle cannot be partitioned into two cliques. Thus every vertex of \(U\) has the same closed neighborhood as \(v\).

If \(z\) touches \(A_i\), the claw condition at a touched vertex forces \(z\) to be complete to one of \(A_{i-1},A_{i+1}\), since those two classes are anticomplete to one another. Say it is complete to \(A_{i+1}\). Repeating the argument at a member of \(A_{i+1}\) forces completeness to \(A_i\) or \(A_{i+2}\). The latter is impossible, since \(z\) already meets \(A_i\), and its neighbors in \(N(v)\) form a clique. So \(z\) is complete to both \(A_i,A_{i+1}\), and anticomplete to all other classes (none is adjacent to both). In particular the members of each \(A_i\) are global true twins (vertices with the same closed neighborhood), and different classes cannot be twins.

Collapse the true-twin classes of all of \(G\) to obtain a connected graph \(H\), assigning each quotient vertex its positive class size \(w_v\). The preceding argument shows that for every vertex of \(H\) its neighborhood induces exactly a 5-cycle. In fact the five local classes do not merge across classes, and \(U\) collapses to the center. Thus \(H\) is 5-regular, has no 4-clique, and every edge is in exactly two triangles.

## 3. Size and independence number of the quotient

Make a 2-dimensional simplicial complex by taking all the triangles of \(H\). It is connected, and the triangle adjacency graph by shared edges is connected: triangles through any one vertex are connected through its link cycle, and one can then follow the connected 1-skeleton. Each edge belongs to two triangles. Consequently over \(\mathbb F_2\) the top cycle space is one-dimensional, since the coefficient of one triangle determines the coefficients of all triangles by propagation across shared edges. If \(q=|V(H)|\), there are \(5q/2\) edges and \(5q/3\) triangles, and Euler–Poincaré gives
\[
                 q/6=1-\beta_1+1\le2.
\]
The positive integer \(q/6\) is therefore 1 or 2. A 5-regular graph on six vertices would be complete, contradicting its links, so \(q=12\), with 30 edges and 20 triangles.

An independent set of four vertices of \(H\) would meet every triangle in one vertex: each of its four vertices belongs to five triangles, all distinct across independent vertices. At any vertex outside the set, the link 5-cycle would then have exactly one marked endpoint on every edge. This would require alternating labels around an odd cycle. Thus \(\alpha(H)\le3\) and \(\alpha(G)\le3\), since an independent set uses at most one vertex per twin class.

## 4. Completing all clique sizes

For \(s=2\), suppose no edge of \(G\) is Tihany. For each quotient edge \(e=uv\), take one vertex in each of its endpoint classes. Its common neighborhood in \(G\) consists of the remaining endpoint-class vertices and the two whole classes at the opposite corners of the triangles incident to \(e\). As every color class of a \((k-2)\)-coloring after deleting this edge must meet that common neighborhood, the sum of the four class sizes is at least \(k\). Sum this over all 30 quotient edges. Each class contributes five times as an endpoint, and five times as an opposite corner (one per triangle through its vertex). Thus \(10|V(G)|\ge30k\). But any of the edge-deletion colorings and \(\alpha(G)\le3\) give \(|V(G)|-2\le3(k-2)\), a contradiction.

For \(s\ge3\), let \(a=\max_{v\in H} w_v\) and \(W=\omega(G)\). Since \(H\) has no 4-clique, \(a\ge W/3\). At a largest class \(v\), each consecutive pair of neighbors in the link cycle has combined weight at most \(W-a\), because together with \(v\) it is a triangle. Summing these five inequalities gives total neighboring weight at most \(5(W-a)/2\). Applied to any vertex of the class, criticality implies
\[
          k\le d_G(v')+1\le a+\tfrac52(W-a)\le2W.
\]
Thus \(s\le \lfloor(k+1)/2\rfloor\le W\). A largest clique of \(G\) uses three classes forming a triangle of \(H\) (every quotient vertex and edge extends to a triangle and weights are positive). Choose \(s\) vertices of that clique meeting all three classes. No outside class can meet its common neighborhood, else the quotient has a 4-clique. Thus its common neighborhood is a clique; the Tihany criterion of §1 finishes the proof.

## 5. Explicit separation from the nearby ranges

Use the icosahedral graph with ring vertices 1 to 10, ring edges at cyclic distance 1 or 2, a pole 0 adjacent to the odd ring vertices and a pole 11 adjacent to the even ring vertices. Each link is a 5-cycle by the two-step ring rotations, the parity swap interchanging poles, and direct inspection at vertices 0 and 1. It is square-free: nonadjacent ring vertices at distance 3 have the two intervening adjacent common neighbors; distance 4 gives the midway ring vertex and its pole; distance 5 has none. A pole and a nonneighbor on the ring share the two adjacent ring neighbors of that nonneighbor (at cyclic distance two from each other); opposite poles share none. Thus nonadjacent pairs have cliques as common neighborhoods. However \(0,1,2,4,6,7\) in that cyclic order is an induced 6-cycle. The four independent triples
\[
 (5,9,11),\quad(3,7,10),\quad(1,4,8),\quad(0,2,6)
\]
color it properly. Uniformly blow up its vertices to \(L\)-cliques. This preserves both excluded induced graphs (neither has true twins), preserves the induced 6-cycle, and no vertex is bisimplicial, because its neighborhood contains a representative 5-cycle. The resulting graph has \(\chi=4L\) (by these four colors expanded \(L\) times and \(\alpha\le3\)), \(\omega=3L\). For \(s=3,\ t=4L-2,\ L\ge4\), this lies outside Song's even-hole-free/bisimplicial theorem, the absence-of-both-4-and-5-holes ranges, and the quoted bounded-ratio \((s,t)\) claw-free results. There is no assertion that the entire unrestricted claw-free conjecture follows.
