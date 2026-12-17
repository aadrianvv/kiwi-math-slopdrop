# Chen–Chvátal lines under polygonal edge attachment

Research draft, 17 December 2026. A uniform local extension, with an explicit mixed-face budget. Not a proof for all outerplanar graphs or for all graph metrics.

For a connected simple finite graph \(G\), write \(l(G)\) for the number of distinct subsets
\[
L_G(p,q)=\{z:d(p,z)+d(z,q)=d(p,q)\ \text{or}\ |d(p,z)-d(q,z)|=d(p,q)\},\qquad p\ne q.
\]
Every such set is a Chen–Chvátal metric line, including a possible universal line.

**Theorem.** Let \(uv\) be an edge of any connected simple finite graph \(A\). Adjoin an internally fresh path \(u=x_0,x_1,\ldots,x_{m-2},x_{m-1}=v\), keeping the edge \(uv\), thus forming an \(m\)-cycle \(C\) in \(G\). For all \(m\ge5\),
\[
 l(G)-l(A)\ \ge\ b_m :=
 \begin{cases}
 m(m/2-2),&m\text{ even},\\[2pt]
 m(m-1)/2-5,&m\text{ odd}.
 \end{cases}
\]
In particular this increases the line count by at least \(m\), two more than the number of new vertices. The old graph and the new facial cycle are isometric in \(G\). A length-4 attachment guarantees a universal line at that step; later attachments need not preserve it.

## 1. Old-line trace on the polygon

An excursion outside \(A\), or outside \(C\), can be replaced by the common edge \(uv\) or a stationary vertex. Hence both metrics restrict unchanged. In particular old lines lift to distinct lines (choose one generator for each distinct old restricted set). It remains to produce new \(C\)-generated lines whose restriction to \(C\) cannot be realized by any old generator.

For \(p\in A\) and an interior vertex \(x_i\),
\[
 d(p,x_i)=\min(d(p,u)+i,\ d(p,v)+m-1-i).
\]
No interior vertex \(x_i\) is between two old points \(p,q\): if their chosen shortest routes to \(x_i\) use the same portal, their concatenation visits the portal twice and can discard the positive excursion; if distinct portals, it can replace the subpath of length \(m-1>1\) by the edge. Membership in an old line is therefore exactly the distance-*difference* equality.

Let \(U\) denote the interior prefix of vertices via \(u\) for every \(p\in A\), and \(V\) the analogous suffix via \(v\). If \(m=2k\), take \(U=\{x_1,\ldots,x_{k-1}\}\) and \(V=\{x_k,\ldots,x_{2k-2}\}\); a tie causes no problem, as \(d(p,u)\) and \(d(p,v)\) differ by at most one. If \(m=2k+1\), take \(U=\{x_1,\ldots,x_{k-1}\}\), \(V=\{x_{k+1},\ldots,x_{2k-1}\}\), and center \(x_k\) at distance \(k+\min(d(p,u),d(p,v))\) from \(p\). For each old generator, restriction contains all or none of \(U\), all or none of \(V\), and if \(U\) is present \(u\) must be exterior or an endpoint on that old line (likewise \(V,v\)). This is because distance differences along the entire \(U\) agree with the difference at \(u\).

For odd \(m\), one additional impossible trace is to omit **exactly** \(U\). Otherwise \(v\) is exterior (or an endpoint) by presence of \(V\); normalize \(D=d(p,v)-d(q,v)>0\) by interchanging \(p,q\). Presence of \(u\), absence of \(U\), and the difference test force \(u\) strictly between \(p,q\). Thus
\[
D=d(p,u)+d(q,u)\ge D+2d(q,v)-2.
\]
If \(d(q,v)=1\), equality in both triangle bounds makes \(q=u\), impossible. So \(q=v\), \(d(p,u)=D-1\). The distances from \(x_k\) to \(p,q\) are \(D-1+k,k\), respectively, with difference \(D-1\) and sum exceeding \(D\). The center is absent, a contradiction. Swapping the two sides excludes a trace omitting exactly \(V\).

## 2. Counting fresh cycle restrictions

In any \(m\)-cycle, for a pair of distance \(d<m/2\), label the shorter arc by its ends and take coordinate \(j\) on the longer arc starting at one end. The only omitted vertices of its metric line occur at integer positions
\[
 m/2-d<j<m/2.
\]
Indeed, writing the endpoints as 0 and \(d\), distances on the longer arc are respectively \(\min(d+j,m-d-j)\) and \(\min(j,m-j)\). On the displayed open interval the distance sum is \(m-d>d\), and the absolute distance difference is less than \(d\). Off it, the difference is exactly \(d\); the whole shorter arc is between the endpoints. All cyclic translates of the omitted interval occur. For even \(m\), antipodal pairs additionally give the whole cycle.

If \(m=2k\ge6\), the nonempty omitted intervals have every size \(1,\ldots,k-2\). There are \(m(k-2)\) distinct proper lines. No such restriction is old-compatible: a missing vertex in \(U\) or \(V\) would omit the whole class of size \(k-1\), and no portal can be omitted while its class is included. Hence all \(m(k-2)\) are fresh.

If \(m=2k+1\ge5\), all lines omit a consecutive interval of size \(1,\ldots,k\), hence \(mk\) distinct restrictions. An old-compatible proper restriction retaining \(U,V\) can omit only the center. Omitting both classes is impossible: for \(k\ge3\), \(2(k-1)>k\); for \(k=2\), the two interior side points are nonadjacent and cannot constitute the length-2 missing interval. If exactly one class is omitted, the holes contain its \(k-1\) consecutive vertices. The holes cannot be exactly that class by §1. The only two possibilities are that class plus its adjacent center or plus its own portal. Thus at most \(1+2+2=5\) old-compatible proper restrictions. This includes the pentagon without a large-side assumption: four single-hole restrictions omitting \(u,x_1,x_3,v\) survive, plus the double hole omitting \(u,v\). That is the required \(b_5=5\). Distinct fresh restrictions yield distinct full lines regardless of their exterior behavior.

For \(m=4\), \(x_1\) is always reached via \(u\) from old vertices, and has distance exactly one greater than theirs to \(u\). Within the square, the same edge \(ux_1\) generates the entire square (bipartite parity). Hence \(L_G(u,x_1)=V(G)\). In any outerplane graph with a terminal quadrilateral bounded face sharing just one edge with the other bounded faces, the two nonportal vertices have degree two, so this gives an actual universal line in the final graph.

## 3. Global scope

Start with any graph \(A_0\) with \(l(A_0)\ge |V(A_0)|\); then successive attachments of polygons of lengths at least 5 preserve the inequality, with surplus at least two for each attachment. Suitable seeds include any single cycle of length other than 4 (counted above) or any finite 2-connected chordal graph (in [Beaudou et al.](https://arxiv.org/abs/1201.6376), Lemma 1 rules out rooted-line coincidence with a simplicial root because there is no cut vertex; their closing argument produces at least \(n\) lines, even in the presence of a universal line).

For a general sequence, let \(T\) and \(Q\) be the number of triangular and quadrilateral attachments *after the seed*. Every step is isometric on the previous graph, so such steps never decrease the total count, regardless of what happens to a particular universal line. The sufficient budget for at least \(n\) lines is
\[
 l(A_0)-|V(A_0)|+\sum_{m\ge5\text{ steps}}(b_m-m+2)\ \ge\ T+2Q.
\]
The right side is a deficit allowance, not a claim that each short face has exactly zero fresh lines. The hypothesis covers mixed sequences without requiring the short faces to occur at a special stage.

In particular, for a finite 2-connected outerplane graph the bounded faces form a weak-dual tree and can be glued by successive edge attachment with fresh interior vertices. This follows by successively peeling a leaf face: only one boundary edge is shared with another bounded face, and all other vertices of that face not on the shared edge lie on its exposed boundary arc and have degree two. Equivalently, the graph is a noncrossing polygon dissection. A connected occupied subtree can serve as initial seed; a subtree all of whose faces are triangular is a 2-connected chordal graph by repeated triangle attachment. Thus all such outerplane graphs with no squares and connected triangular region (or no triangles at all) have at least \(n\) lines. The budget permits further disconnected triangular regions and square attachments. The construction also works for graphs not outerplanar, such as repeated attachments on the same edge, and even for arbitrary qualifying non-planar seeds.

This is a nontrivial range beyond low-diameter, locally connected, or previously studied hereditary graphs. For example take a pentagon \(0,1,\ldots,4\) and attach pentagons across \(01\) and \(12\), with fresh vertex triples \(5,6,7\) and \(8,9,10\). The graph has 11 vertices, diameter 4, precisely 35 lines and no universal line. It is not locally connected (a degree-two ear vertex has nonadjacent neighbors), not bipartite, and its induced \(C_5\) is neither chordal, nor with a cut vertex, nor with a proper nonsingleton module; it is not distance-hereditary (the induced four-vertex path in that cycle shortens in the ambient graph).

```python
from itertools import combinations
n = 11
edges = [(i,(i+1)%5) for i in range(5)]
for path in [(0,5,6,7,1), (1,8,9,10,2)]:
    edges.extend(zip(path,path[1:]))
d = [[0 if i==j else n for j in range(n)] for i in range(n)]
for u,v in edges: d[u][v] = d[v][u] = 1
for k in range(n):
    for i in range(n):
        for j in range(n):
            d[i][j] = min(d[i][j],d[i][k]+d[k][j])
L = {sum(1<<z for z in range(n) if d[p][q] in
         (d[p][z]+d[z][q], abs(d[p][z]-d[z][q])))
     for p,q in combinations(range(n),2)}
assert max(map(max,d))==4 and len(L)==35 and (1<<n)-1 not in L
```

Priority: [Chen–Chvátal's original question](https://doi.org/10.1016/j.dam.2007.05.036) (2008) and [Chvátal's 2018 survey](https://arxiv.org/abs/1812.06288) concern all finite metric spaces. The graph-metric cases of [Beaudou et al.](https://arxiv.org/abs/1201.6376) and [Aboulker–Kapadia](https://doi.org/10.1016/j.ejc.2014.06.009) cover chordal and distance-hereditary graphs; [Aboulker–Matamala–Rochet–Zamora](https://arxiv.org/html/1606.06011v1) cover the larger hereditary cut-vertex/module class, but induced long cycles exclude it. [Matamala–Zamora](https://doi.org/10.1002/jgt.22574) cover the stronger lines-plus-bridges bound for bipartite graphs apart from two exceptions; that already gives line count for bridgeless all-even examples, but not the local gain or mixed odd graphs. [Matamala–Villarroel-Sepúlveda](https://arxiv.org/abs/2512.12047) cover diameter 3 and [Locally Connected Graphs: Metric Properties](https://doi.org/10.1002/jgt.70116) covers locally connected graphs. Targeted searches for Chen–Chvátal outerplanarity/edge sums did not find the displayed uniform local gain, nor an exact general outerplanar result. No claim for unrestricted outerplanarity, short-ear budgets beyond what is stated, or the full conjecture.