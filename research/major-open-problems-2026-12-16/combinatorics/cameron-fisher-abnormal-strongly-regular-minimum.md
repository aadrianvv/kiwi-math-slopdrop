# Cameron–Fisher's abnormal strongly regular graphs exist, first on 28 vertices

Research draft, 19 December 2026. Independently checked and re-enumerated; no external peer review.

**Theorem.** A nontrivial connected strongly regular graph with an abnormal triple exists. Its least possible order is 28, at which there is up to isomorphism precisely one example: the Chang graph obtained by Seidel switching the triangular graph \(T(8)\) on a perfect matching of the underlying \(K_8\).

This answers [Cameron–Fisher Problem BCC16.16 (DM329), on p. 36 of the editor's collected problem list](https://maths.qmul.ac.uk/~pjc/bcc/allprobs.pdf#page=36), posed at the [1997 conference](https://webspace.maths.qmul.ac.uk/p.j.cameron/pjcatbcc.html) and published in Discrete Mathematics 197/198 (1999), 799–812 ([proceedings](https://doi.org/10.1016/S0012-365X(99)90151-6)). An abnormal triple consists of distinct \(x,y,z\) with \(x\not\sim y,z\), \(y\sim z\), and \(N(x)\cap N(y)=N(x)\cap N(z)\). This is the intended nontrivial connected case, so \(\mu>0\). If a convention allows disconnected strongly regular graphs with \(\mu=0\), two disjoint nontrivial cliques trivially have such a triple; connected complete multipartite graphs cannot have one. The Chang graphs and their switching descriptions are classical; the identification of the witness and minimum concern the posed neighborhood property, not discovery of the graph.

## 1. An explicit witness

Write vertices of \(T(8)\) as the two-element subsets of \(\{0,\ldots,7\}\), with intersection as adjacency. Let \(M=\{01,23,45,67\}\). Complement just the adjacencies between \(M\) and its complement. Every vertex of \(M\) had 12 of its 24 cross neighbors before the switch (and no same-side neighbors), and each vertex outside \(M\) had two of its four cross neighbors, so regular degree 12 is preserved.

For completeness, in the triangular graph the two common-neighbor counts are 6 and 4 (an intersecting pair has the five other edges on the common endpoint and the edge on its other two endpoints, while two disjoint pairs have four crossing edges). Its adjacency matrix therefore satisfies \(A^2=8I+2A+4J\). The Seidel matrix \(J-I-2A\) has eigenvalues in \(\{3,-9\}\): its all-ones eigenvalue is 3, and on the all-ones orthogonal complement the adjacency eigenvalues are \(4,-2\). The switch conjugates the Seidel matrix by the sign matrix of \(M\). Since the switched graph remains 12-regular, its adjacency matrix \(A'\) likewise has \((A')^2-2A'-8I=0\) on the all-ones orthogonal complement, and this polynomial has eigenvalue 112 on the all-ones line. Thus \((A')^2=8I+2A'+4J\), proving the advertised parameters \((28,12,6,4)\).

Take \(x=23,\ y=02,\ z=03\). The pair \(y,z\) is adjacent without switching (both lie outside \(M\)), whereas the original edges \(xy,xz\) are deleted. The switched neighbors of \(x\) are precisely the pairs disjoint from \(23\) and outside \(M\). Among those, adjacency to \(y\), or to \(z\), is exactly incidence to 0. Both intersections equal \(\{04,05,06,07\}\).

## 2. Least order

Write \((v,k,\lambda,\mu)\) for the parameters. We may assume \(0<\mu<k\): if \(\mu=k\), nonneighbors have identical neighborhoods and the graph is complete multipartite, so two nonneighbors of \(x\) cannot be adjacent. Necessarily \(\lambda\ge\mu\) since the shared intersection is contained in \(N(y)\cap N(z)\). The triple intersection is precisely that shared size-\(\mu\) set. Inclusion-exclusion, and the fact that \(x\) is missing from this union, give
\[
 |N(x)\cup N(y)\cup N(z)|=3k-\lambda-\mu\le v-1.
\]
Together with handshaking, the standard length-two double count \(k(k-\lambda-1)=(v-k-1)\mu\), and the adjacency eigenvalue multiplicities, this leaves for \(v\le28\) only
\[
 (16,6,2,2),\qquad (25,8,3,2),\qquad (28,12,6,4).
\]
Here is a transparent integer replay. On \(\mathbf 1^\perp\) the eigenvalues are the two roots of \(t^2-(\lambda-\mu)t-(k-\mu)\). An irrational discriminant square root would force their multiplicities equal by rational trace, and then \(2k+(v-1)(\lambda-\mu)=0\), impossible. For integer square root \(s\), the larger root has multiplicity \(\frac{1}{2}(v-1-(2k+(v-1)(\lambda-\mu))/s)\). Both multiplicities are positive for a noncomplete graph with an edge (otherwise \(A\) is a scalar on \(\mathbf 1^\perp\)). The following replay uses only small exact integers.
\[
\begin{array}{c|c|c}
(v,k,\lambda,\mu)&s&\text{multiplicities}\\\hline
(16,6,2,2)&4&6,9\\
(25,8,3,2)&5&8,16\\
(28,12,6,4)&6&7,20
\end{array}
\]

~~~python
rows = []
for v in range(4, 29):
    for k in range(2, v-1):
        for l in range(1, k):
            for m in range(1, l+1):
                if (v*k % 2 or 3*k-l-m > v-1
                    or k*(k-l-1) != (v-k-1)*m):
                    continue
                D, z = (l-m)**2 + 4*(k-m), 2*k+(v-1)*(l-m)
                for s in range(1, 2*v):
                    if s*s == D and z % s == 0:
                        t = v-1-z//s
                        if t % 2 == 0 and 0 < t < 2*(v-1):
                            rows.append((v,k,l,m))
assert rows == [(16,6,2,2),(25,8,3,2),(28,12,6,4)]
~~~

For \((16,6,2,2)\), the two common neighbors of \(x,y,z\) would themselves have at least three common neighbors, impossible regardless of their adjacency.

For \((25,8,3,2)\), call the two common neighbors \(a,b\). Since \(a,b\) have at least three common neighbors, they are adjacent. In the graph induced by \(N(a)\), there are eight vertices of local degree three, and every nonadjacent pair has at most one common neighbor in this local graph (it has only \(\mu=2\) common neighbors globally, one already \(a\)). The vertices \(b,y,z\) are a triangle there. Every triangle vertex has one neighbor outside the triangle. That neighbor for \(b\) is \(x\), not adjacent to \(y,z\). If the two other triangle vertices shared an external neighbor, the third triangle vertex and this neighbor would be nonadjacent and share the first two, impossible. Thus the three external neighbors are distinct. They are pairwise nonadjacent: an edge joining the external neighbors of two triangle vertices would give two common neighbors to the first triangle vertex and the second external neighbor, a nonadjacent pair. Each of the three external neighbors must consequently be adjacent to both of the only two remaining local vertices, again violating the local common-neighbor bound. This eliminates order 25.

## 3. Uniqueness at the minimum; source distinction

By Chang's classical classification (1959–60), the four graphs with parameters \((28,12,6,4)\) are \(T(8)\) and the Seidel switches on a perfect matching, \(C_3\sqcup C_5\), and \(C_8\) in \(K_8\). See [Brouwer's source page with the original references and switching sets](https://aeb.win.tue.nl/drg/graphs/Chang.html) and [Cameron–Goethals–Seidel–Shult, Theorem 2.12 and figure discussion](https://research.tue.nl/files/4386333/696566.pdf#page=12). The following direct replay tests the defining equality, without graph-isomorphism or SRG software. Counts distinguish the set \(\{y,z\}\) without ordering it; \(x\) is distinguished. The count 24 is not needed to prove existence or minimal order.

~~~python
from itertools import combinations
V = list(combinations(range(8),2))
def cyc(*w):
    return [tuple(sorted(e)) for e in zip(w, w[1:]+w[:1])]
Ms = [set(), {(0,1),(2,3),(4,5),(6,7)},
      set(cyc(0,1,2)+cyc(3,4,5,6,7)), set(cyc(*range(8)))]
def count(M):
    def adj(u,v):
        return u != v and (bool(set(u)&set(v)) ^
                           ((u in M) != (v in M)))
    N = {u:{v for v in V if adj(u,v)} for u in V}
    return sum(y in N[z] and N[x]&N[y] == N[x]&N[z]
               for x in V for y,z in combinations(set(V)-N[x]-{x},2))
assert list(map(count, Ms)) == [0,24,0,0]
~~~

The conference editor's list and Cameron's own source page retain the abnormal-triple existence question. Targeted searches for the literal question, the numbered problem, and the abnormal neighborhood property in Chang graphs did not locate a later answer. The graph and the order-28 parameter classification are explicitly not claims of novelty.
