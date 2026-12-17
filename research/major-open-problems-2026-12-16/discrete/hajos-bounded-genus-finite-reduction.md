# Hajós's cycle conjecture reduces to order linear in Euler genus

The exact target is Hajós's 1968 conjecture that every nonempty simple Eulerian graph on \(n\) vertices has an edge partition into at most \(\lfloor(n-1)/2\rfloor\) simple cycles. Here “Eulerian” includes disconnected graphs with all degrees even. The new conclusion is an order-linear-in-genus **finite reduction**, not the conjecture for the torus or any full positive-genus class. The main new step is one cycle-paid gadget valid on every infinite flat triangular limit, including both circumference-three cylinders. Earlier comparators: [Seyffarth (1992)](https://www.sciencedirect.com/science/article/pii/0012365X9290610R) proves the exact planar conjecture; [Fan–Xu (2002)](https://www.sciencedirect.com/science/article/pii/S0012365X01002904) prove the projective and \(K_6^-\)-minor-free cases; [Xu–Wang (2005), Theorem 12](https://www.cs.cityu.edu.hk/~lwang/research/dam05.pdf#page=11) prove a \(\lfloor(n+3)/2\rfloor\) bound on the torus; their Lemma 7 supplies a topology-independent mini-vertex reduction used below. [Fuchs–Gellert–Heinrich](https://arxiv.org/abs/1705.07066) prove the conjecture through pathwidth six via local reductions. The [Davis partial](https://itsdavis.com/solved-conjectures/results/hajos-cycle-decomposition/proof/) uses weighted routing across even cuts, not flat neighborhoods or fixed-genus finite reduction. Targeted primary and repository searches found no exact overlap with the statement below.

**Theorem.** There is an absolute computable constant \(C\) such that for every nonnegative integer \(\gamma\), writing \(\mathcal C_\gamma\) for the simple Eulerian graphs embeddable in a closed surface of Euler genus at most \(\gamma\), the following are equivalent:

1. Every nonempty member of \(\mathcal C_\gamma\) satisfies Hajós's bound.
2. Every member of \(\mathcal C_\gamma\) on between \(1\) and \(C(\gamma+1)\) vertices satisfies it.

More explicitly, every member exceeding that order can be reduced by the operations below with a certified cycle budget to smaller members of \(\mathcal C_\gamma\), where the decrease is lexicographic in \((|V|,|E|)\). Iterating gives a Hajós decomposition or a bounded-order terminal counterexample. The converse implication for an individual failed terminal graph is not claimed: failure of a reduced graph need not mean that the original graph fails.

## 1. Paid reductions, including embedding preservation

The budget \(n-1\) before dividing by two is additive on the blocks of a connected graph: \(\sum_B(|V(B)|-1)=n-1\), and it is subadditive when summing over disconnected components. Every block of an Eulerian graph is Eulerian: any initial partition of its edges into simple cycles lies blockwise. Hence splitting into components or blocks is valid, even with degree-zero singletons, and we may assume connectedness and 2-connectedness on the only unresolved pieces. In a nontrivial 2-connected simple graph there are no bridges or degree-one vertices.

A degree-two vertex with nonadjacent neighbors can be suppressed without costing a cycle. The new edge can be drawn along the old two-edge path; lifting a cycle through it preserves simplicity. Removing an isolated vertex likewise costs nothing if one remains in the nonempty-graph setting.

Call a vertex of degree two or four a mini-vertex. Use the reducible mini-vertices of Xu–Wang, [definitions and Lemmas 4–5, pp. 151–152](https://www.cs.cityu.edu.hk/~lwang/research/dam05.pdf#page=5). At degree two the condition is nonadjacency of the neighbors. At degree four the induced neighbor graph is nonregular and, when it has just one edge, deletion of the vertex does not increase the number of blocks. Their reduction at a reducible degree-four vertex \(v\) chooses complementary neighbor pairs \(ab\in E\) and \(cd\notin E\), deletes \(vc,vd\), and adds \(cd\); \(v\) remains adjacent to \(a,b\). The existence of a mixed pairing for a nonregular graph on four vertices is elementary: if throughout the three pairs of opposite edges the two statuses agree then all four degrees agree. The number of edges falls by one and parity is preserved.

For clarity, this degree-four reduction preserves embeddability in the **same surface**, even if the two spoke pairs alternate. Temporarily remove the kept spokes \(va,vb\) too, smooth the remaining path \(c-v-d\) into \(cd\), and reinsert \(v\) as the interior vertex of a two-edge path \(a-v-b\) drawn just beside the existing edge \(ab\). This works inside a narrow disk neighborhood of that edge and does not use the old location of \(v\). Any cycle decomposition of the reduced graph lifts without adding cycles. If the cycle using \(cd\) avoids \(v\), simply expand the edge to \(c-v-d\). Otherwise that cycle also uses \(a-v-b\). Removing \(cd\) and \(a-v-b\) from it leaves two disjoint paths from \(\{a,b\}\) to \(\{c,d\}\). Join them by \(c-v-d\) and close with \(ab\); the old cycle containing \(ab\), which could not have used \(v\), is closed instead by \(a-v-b\). Both replacement cycles are simple and account for the same edges.

We use exactly the following topology-independent redex from [Xu–Wang (2005), Lemma 7, pp. 152–153](https://www.cs.cityu.edu.hk/~lwang/research/dam05.pdf#page=6). In a 2-connected graph on more than seven vertices, any two non-reducible mini-vertices \(u,v\) are simultaneously reducible after deletion of the edges of a cycle through them, unless they are a twin pair. Simultaneously reducible means each becomes isolated or suppressible of degree two, and in the degree-two pair the suppressions can both be made in the simple graph. Their exclusion of a common 4-cycle in the residual graph prevents introducing the same new edge twice. A twin pair is nonadjacent degree-four vertices with each of their neighbor sets inducing \(K_4\), whose neighbor-set intersection induces a three-vertex clique that is a cut. We require this lemma only for simple even graphs. All the paid operations in this redex are edge deletions and degree-two suppressions, so preserve the surface. The deleted cycle is paid by the two deleted vertices, even if the result disconnects.

We will add one more reduction. Suppose two edge-disjoint simple cycles \(C_1,C_2\) share four designated vertices of degree six. In the graph after removing their edges, suppose the four designated vertices are independent of degree two, their remaining neighbor pairs are nonadjacent there, and their unordered pairs are distinct. Then suppress all four, paying for the two cycles exactly: \(2+\lfloor(n-4-1)/2\rfloor=\lfloor(n-1)/2\rfloor\). This also preserves embeddability. Independence ensures none of the suppressions changes the spokes at any of the others. The distinctness ensures no new parallel edges. We call this a paid four-vertex patch.

## 2. A paid patch on every infinite flat triangular surface

Let the planar triangular lattice in integer coordinates have directions \((1,0),(0,1),(1,-1)\) and their negatives, with each geometric edge made unit length. Consider a connected infinite locally finite simplicial surface triangulated by unit equilateral triangles, with six triangles at each vertex and a simple 1-skeleton. This is a complete flat surface. To see completeness concretely, the six-triangle closed star of a vertex is a compact Euclidean hexagon and its metric distance from the vertex to every boundary segment is \(\sqrt3/2\) within the star. Every point of a triangle lies within \(1/\sqrt3\) of some vertex of that triangle. The path from that vertex to the point followed by any short path exiting the star has length at least \(\sqrt3/2\) at first exit. Thus every point has a ball of radius at least \(\sqrt3/2-1/\sqrt3>0\) contained in a compact vertex star; any Cauchy sequence eventually lies in one such compact star.

The universal cover is the Euclidean plane with its triangular tiling (equivalently develop the complete simply connected flat metric; each lifted triangle successively develops to its lattice neighbor). The deck group acts by tiling-preserving Euclidean isometries freely and discretely. Nonidentity orientation-preserving elements are translations, since a nontrivial planar rotation has a fixed point. Its translation subgroup is a discrete subgroup of the lattice, of rank at most one: rank two would give a compact quotient with finitely many triangles, contrary to infinitude. If the rank is zero, an orientation-reverser would have to be a glide reflection whose square is a nontrivial translation, impossible. So the surface is the plane. If the rank is one, its orientation-preserving cover is a cylinder \(\mathbb T/\langle u\rangle\) with period vector \(u\), where \(\mathbb T\) is the triangular lattice. The graph on that cover is simple of degree six (the projection to the given simple triangulation is locally bijective). Any reversing deck element is a glide along an axis parallel to \(u\), since its square is a nonzero multiple of \(u\). All reversing elements differ by parallel translations, hence have the same axis. A fixed finite induced patch of the cylinder can be translated by lattice vectors arbitrarily far away from that axis, so it embeds in the unoriented quotient with its needed neighborhoods and no extra identifications or edges. It thus suffices to find patches in the plane and translation cylinders with six distinct neighbors at every vertex.

**Plane and periods of lattice length at least four.** If the period is nonzero, put \(L=\|u\|_{\mathbb T}=\max(|u_1|,|u_2|,|u_1+u_2|)\). By a lattice dihedral symmetry and changing the sign of the period, write \(u=(L,-j)\) with \(\lceil L/2\rceil\le j\le L\): move to a cone where the coordinates are \(p,q\ge0\) with \(p+q=L\), then use successive direction bases and swap \(p,q\) if needed. Take the two rectangular perimeter cycles
\[
[-2,2]\times[0,1],\qquad [-1,1]\times[-1,2]
\]
along the two axial directions. They share the four vertices \((\pm1,0),(\pm1,1)\) and no edges. Their residual pairs at those vertices are the two diagonal neighbors, with directions \(\pm d\), \(d=(1,-1)\). For \(L\ge5\) distinct vertices of the cycles remain distinct by the first coordinate; for \(L=4\) the extreme first-coordinate columns only use second coordinates 0 or 1, so they cannot identify under \(j\ge2\). The four shared vertices remain independent in the residual graph: the only original direct adjacencies among them are vertical perimeter edges already deleted, and extra cylinder adjacencies require a first-coordinate displacement at least \(L-1>2\). The endpoints of a proposed fill pair are nonadjacent since their first-coordinate difference 2 is not 0 or \(\pm1\) modulo \(L\). Fill pairs could coincide only in reversed order, which requires \(4d\) to be a period vector and the two centers to differ by \(2d\) modulo the period. This forces \(L=j=4\), but the second-coordinate differences of the centers are only 0 or \(\pm1\), not 2 modulo 4. The plane claim is the same without any identifications.

**Periods of length three.** Smaller lengths would identify a vertex with a neighbor or two distinct neighbors of a vertex, incompatible with a simple 6-regular triangulation. Up to lattice symmetry, a period of length three is \((3,0)\) or \((2,1)\). The following are explicit cycle lists, read cyclically in integer coordinates modulo the period. The displayed four residual pairs are all the remaining neighbors of the indicated shared vertices after the two cycles' edges are removed.

For \(u=(3,0)\):
\[
\begin{aligned}
C_1&=[(0,-1),(2,0),(1,0),(1,-1),(2,-1),(2,-2),(1,-2),(2,-3),(0,-3),(0,-2)],\\
C_2&=[(0,0),(1,-1),(1,-2),(0,-2),(2,-1),(0,-1)].
\end{aligned}
\]
The residual pairs at \((1,-1),(2,-1),(1,-2),(0,-2)\) are respectively
\[
[(0,-1),(2,-2)],\quad [(2,0),(1,0)],\quad [(1,-3),(0,-1)],\quad [(2,-2),(1,-3)].
\]
For \(u=(2,1)\):
\[
\begin{aligned}
C_1&=[(0,0),(1,0),(1,1),(0,2),(0,1),(1,2)],\\
C_2&=[(0,0),(0,-1),(1,-1),(0,-3),(0,-2),(1,0),(0,1),(1,3),(0,3),(0,2),(1,2),(1,1)].
\end{aligned}
\]
The residual pairs at \((0,0),(1,0),(1,1),(1,2)\) are respectively
\[
[(0,1),(1,-1)],\quad [(0,-1),(1,-1)],\quad [(0,1),(0,-1)],\quad [(1,3),(0,3)].
\]
Check by subtracting \(k u\) with \(k=\lfloor x/u_1\rfloor\) to bring a vertex's first coordinate into \([0,u_1)\). Each cycle is simple and uses lattice edges, their edges do not coincide, the four centers have no residual center-to-center edge, and none of the remaining neighbor pairs is an edge unless it was deleted. All fill pairs are distinct. For example the \([(2,0),(1,0)]\) fill in the first cylinder is exactly an edge of \(C_1\), not an edge in the residual graph. These modular tests were replayed with exact integer arithmetic; see the standalone short verifier in §5.

## 3. Uniform flat-ball radius

There is an absolute integer \(R\ge2\) such that every rooted induced ball of graph radius \(R\) with sphere \(R\) nonempty, all degrees six within the ball's interior and all full stars there triangular in an ambient cellular embedding, and degrees at most six in the ball, contains a paid patch with its needed neighbors completely in the ball. One can restrict to balls in which every interior vertex has a complete 6-cycle link of triangular faces. The incidences of these faces are part of the ball data.

Suppose not. For radii tending to infinity, take such bad balls and extract a subsequence stabilizing each smaller rooted induced ball, including its triangles. Degree six and the finitely many finite rooted incidence possibilities permit a diagonal subsequence. The limit has a vertex at every finite distance because the radius-\(R\) spheres were nonempty; every finite star eventually belongs to the corresponding interior and is a triangular 6-cycle link. The resulting connected infinite simplicial surface is as in §2. A repeated same triangle on both sides of one edge cannot occur at a complete degree-six star with a 6-cycle link; simple cellular triangles are genuine faces in the present data. The finite patch and all its needed induced adjacencies in §2 would appear in the stabilized finite balls, a contradiction. This also describes why both plane and finite-width cylinders must be checked; a limit need not be a plane.

The radius \(R\) is computable without assuming the original conjecture: enumerate at radius \(R\) all bounded-degree rooted induced-ball structures with a nonempty \(R\)-sphere, complete triangular 6-cycle links in their interiors, and compatible triangular incidences throughout (faces are simple, and each edge has at most two faces). Test all possible paid patches whose four vertices have all six neighbors present. Run through increasing \(R\) and stop once none fail. The compactness proof applies to these local finite structures as well: restriction to smaller balls preserves the required interior data, with adjacency absence retained because it is induced, and a hypothetical sequence of failures would stabilize to exactly the surfaces just classified. This is an effective finite enumeration, not a practical claimed value of \(R\).

## 4. Why bounded genus gives the paid patch, and the linear order bound

Start from a 2-connected simple Eulerian graph \(G\) of order \(n>7\) embeddable in Euler genus at most \(\gamma\). If the old redexes in §1 do not apply, then either there is at most one mini-vertex, or all \(h\ge2\) mini-vertices are pairwise twins. In the latter case they are independent of degree four. Fix one mini-vertex \(v\), let \(S=N(v)\) of size four, and note that each of the other \(h-1\) mini-vertices has three neighbors in \(S\). The sum of degrees in \(S\) is therefore at least \(4+3(h-1)=3h+1\). All vertices outside the \(h\) mini-vertices and \(S\) have degree at least six, so \(2m\ge4h+(3h+1)+6(n-h-4)=6n+h-23\). This counting does not need the common triple of all twin pairs to be the same.

Choose a cellular embedding in some surface of Euler genus \(\gamma'\le\gamma\): cap the boundary curves of a connected ribbon neighborhood in an existing embedding. Capping cannot increase Euler genus, since each complementary compact surface with nonempty boundary has Euler characteristic at most its number of boundary components. There are no faces of length 1 or 2, by simplicity and 2-connectivity, so \(2m\le6n-12+6\gamma'\). In particular in either mini case \(h\le6\gamma+23\). Put
\[
D_-=\sum_{v}(6-d(v))_+,\quad D_+=\sum_v(d(v)-6)_+.
\]
Then \(D_-\le4h\le24\gamma+92\), and \(D_+\le6\gamma+D_-\le30\gamma+92\). The total face excess is
\[
\sum_F(|F|-3)=3n-m-6+3\gamma'\le D_-/2+3\gamma\le15\gamma+46.
\]
Let \(B\) be the set of vertices of degree other than six or incident with a nontriangular face. The degree exceptions are at most \(h+D_+\); for the face exceptions charge each nontriangular face at most \(|F|\le4(|F|-3)\) vertices, counting boundary occurrences only increases the bound. Thus \(|B|\le300(\gamma+1)\), and \(\sum_{v\in B}d(v)\le6|B|+D_+\le1900(\gamma+1)\) (the preceding unrounded count is \(96\gamma+299\)).

The number of vertices within distance \(R\) from \(B\) is at most
\[
|B|+\left(\sum_{v\in B}d(v)\right)\sum_{i=0}^{R-1}5^i.
\]
Use paths leaving their last bad vertex and branching only through degree-six vertices thereafter, excluding immediate backtracks. This is linear in \(\gamma+1\), not a bound by the possibly large maximum degree raised to the \(R\)th power. If \(n>10^4\cdot5^R(\gamma+1)\), choose a root outside all those bad neighborhoods. Its ball is flat with triangular stars in its interior, and sphere \(R\) is nonempty: the smaller ball in a graph with degree-six vertices through radius \(R\) has size at most \(1+6\sum_{i<R}5^i\), and the graph is connected. All faces meeting the ball's interior are triangles whose vertices belong to the ball, and the rotations around interior vertices give the required full 6-cycle links. Apply §3 and the paid four-vertex patch of §1. This proves the theorem with the absolute computable constant \(10^4\cdot5^R\).

No small-case enumeration up to this threshold was performed. In particular the finite reduction says neither that the 2005 additive-two excess on the torus is already removed nor that all large toroidal graphs have the bound unconditionally. It shows that any terminal minimal counterexample on a bounded-genus surface must have bounded order, with linear dependence on Euler genus.

## 5. Exact two-cylinder fixture verifier

Run with Python 3; no dependencies. The test does not search for a gadget; it verifies the displayed fixed lists.

~~~python
D = [(1,0),(-1,0),(0,1),(0,-1),(1,-1),(-1,1)]
fixtures = [
    ((3,0),
     [(0,-1),(2,0),(1,0),(1,-1),(2,-1),(2,-2),(1,-2),(2,-3),(0,-3),(0,-2)],
     [(0,0),(1,-1),(1,-2),(0,-2),(2,-1),(0,-1)],
     [(1,-1),(2,-1),(1,-2),(0,-2)]),
    ((2,1),
     [(0,0),(1,0),(1,1),(0,2),(0,1),(1,2)],
     [(0,0),(0,-1),(1,-1),(0,-3),(0,-2),(1,0),(0,1),(1,3),(0,3),(0,2),(1,2),(1,1)],
     [(0,0),(1,0),(1,1),(1,2)]),
]
for (p, q), A, B, S in fixtures:
    def normal(x):
        k = x[0] // p
        return (x[0]-k*p, x[1]-k*q)
    def nbrs(x):
        return {normal((x[0]+a,x[1]+b)) for a,b in D}
    def edge(x,y):
        return tuple(sorted((normal(x),normal(y))))
    used = set()
    for cycle in [A,B]:
        assert len({normal(x) for x in cycle}) == len(cycle)
        for i,x in enumerate(cycle):
            y = cycle[(i+1) % len(cycle)]
            e = edge(x,y)
            assert normal(y) in nbrs(x) and e not in used
            used.add(e)
    suppressed = {normal(x) for x in S}
    fills = set()
    assert len(suppressed) == 4
    for x in S:
        nbr = nbrs(x)
        assert len(nbr) == 6
        rem = [y for y in nbr if edge(x,y) not in used]
        assert len(rem) == 2 and not suppressed.intersection(rem)
        y,z = rem
        e = edge(y,z)
        assert (z not in nbrs(y) or e in used) and e not in fills
        fills.add(e)
    print((p,q), len(A), len(B), len(fills))
~~~

Output: \((3,0),10,6,4\), and \((2,1),6,12,4\).
