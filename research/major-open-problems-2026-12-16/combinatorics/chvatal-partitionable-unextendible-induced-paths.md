# A \(P_4\) need not extend to \(P_5,\overline{P_5}\), or \(C_5\) in a partitionable graph

Research draft, 18 December 2026. Independently checked internally; not externally peer reviewed.

**Result.** For every pair of integers \(r,s\ge3\) there is an \((r,s)\)-partitionable graph with an induced four-vertex path that is contained in none of \(P_5,\overline{P_5},C_5\) as an induced five-vertex subgraph. The parameters are its actual stability and clique numbers. If one of the parameters is two, the partitionable graphs are odd holes or their complements, and the \(P_5/\overline{P_5}\) enlargement property does hold except at the excluded \(C_5\). Thus the counterexamples start at the smallest possible order, ten.

The literal target is [Chvátal, *Perfect Problems*, Problem 3.3](https://users.encs.concordia.ca/~chvatal/perfect/problems.html#partitionable), an online list created in 2000 and last updated in 2006, drawing on the 1993 DIMACS workshop. It asks for a \(P_5\) or \(\overline{P_5}\) enlargement of every \(P_4\) in every partitionable graph other than \(C_5\). The further displayed assertion there allowing \(C_5\) as a third enlargement also fails as written. This does not contradict the cited journal results: the [1985 star-cutset lemma](https://doi.org/10.1016/0095-8956(85)90049-8) states the star-cutset obstruction for **minimal imperfect** graphs, and the [1987 partner-decomposition paper](https://doi.org/10.1016/0095-8956(87)90010-4), Theorem 2, gives 3-chaining of induced \(P_4\)'s when neither the graph nor its complement has a star cutset. Distinct paths overlapping in three vertices need not induce one of the three listed five-vertex supergraphs; see the explicit example below.

## 1. A partitionable family with free pairs

Put \(n=rs+1\), with vertices \(\mathbb Z/n\mathbb Z\) represented by \(0,\ldots,n-1\). Force edges when the absolute difference of the two representatives is \(jr\) or \(jr+1\) for some \(1\le j\le s-1\). Force nonedges when the cyclic distance is at most \(r-1\). These two types are disjoint. All other pairs are free.

Take \(A=\{0,\ldots,r-1\}\) and \(B=\{0,r,\ldots,(s-1)r\}\). Every translate of \(A\) is stable: the cyclic distances between its pairs are at most \(r-1\). Every translate of \(B\) is a clique: its nonzero differences are the residues \(\pm jr\), and \(n-jr=(s-j)r+1\). The map \((a,b)\mapsto a+b\) is a bijection from \(A\times B\) to \(\{0,\ldots,n-2\}\). Thus deleting any \(x\) gives the partition by stable sets \(\{x+1+b+A:b\in B\}\) and the partition by cliques \(\{x+1+a+B:a\in A\}\), with residues taken modulo \(n\). These partitions prove the stated partitionability for every choice of the free pairs. They also rule out a larger clique or stable set: choose a deletion outside such a set and use its intersection bound with the opposite partition. Such a deletion exists since \(G\) has both an edge and a nonedge.

This is the two-digit instance of the classical [Chvátal–Graham–Perold–Whitesides near-factorization construction, 1979, §2](https://mathweb.ucsd.edu/~ronspubs/79_11_perfect_graph.pdf#page=8). The problem page itself describes the indifferent-pair freedom, including the opposite pairs when \(r=s=3\). The contribution here is the selection of a path and free pairs obstructing its enlargement, not a new construction of partitionable graphs.

## 2. Arbitrary parameters \(r\ge4,s\ge3\)

Designate the ordered vertices
\[
(a,b,c,d)=(0,r,2r+2,r+2).
\]
The path edges \(ab\) and \(cd\) are forced. The pair \(bc\) has absolute difference \(r+2\) and is free, so make it an edge. The pair \(bd\) is a forced nonedge. Make \(ad\), also free, a nonedge. The pair \(ac\), of difference \(2r+2\), is not a forced edge: it is already a nonedge if \(s=3\), and is free if \(s>3\), in which case make it a nonedge. This gives the stated induced path.

For a vertex \(v\) outside the path, the forbidden patterns for its neighborhood on the path are precisely
\[
\{a\},\ \{d\},\quad
\{a,b,c,d\}\setminus\{b\},\ 
\{a,b,c,d\}\setminus\{c\},\quad
\{a,d\}.
\tag{1}
\]
A \(P_5\) can add only a new end to its induced \(P_4\), and the endpoints of the complementary \(P_4\) are \(b,c\); this proves the first four possibilities. A \(C_5\) adds a common neighbor of the original endpoints and neither middle vertex.

Here are two useful restrictions on the prescribed entries of the neighborhood of \(v\).

* Both endpoints cannot be forced neighbors. A forced neighbor of \(a\) has representative at least \(r\), with residue \(0\) or \(1\) modulo \(r\). If \(v\ge d\), being a forced neighbor of \(d\) would require residue \(2\) or \(3\), disjoint since \(r\ge4\). If \(v<d\), the only possible representatives adjacent to \(a\) are \(r,r+1\), too close to \(d\) to be forced adjacent to it.
* Neither endpoint can be a forced neighbor while both middle vertices are forced nonneighbors. Being a forced nonneighbor of \(b\) puts \(v\) in \([1,2r-1]\), with no wrap. In that interval a forced neighbor of \(a\) outside the path could only be \(r+1\), whose difference from \(c\) is \(r+1\), a forced edge. A forced neighbor of \(d\) in the interval could only be \(1\) or \(2\): on its right the interval goes at most \(r-3\) past \(d\), and on its left the permitted differences are \(r,r+1\). Their differences from \(c\) are \(2r+1,2r\), both forced edges because \(s\ge3\).

If all four entries are prescribed, (1) is excluded by the two restrictions. If at least two entries are free, there are at least two even-cardinality completions, and \(\{a,d\}\) is the only forbidden even one. If exactly one entry is free, the unique even completion could equal \(\{a,d\}\) only if either both endpoints were forced on or one endpoint was forced on and both middle vertices forced off. The restrictions exclude both alternatives. Consequently all outside neighborhoods can be completed to avoid (1). The choices for distinct outside vertices use disjoint pairs, and all remaining free pairs can be set arbitrarily. This proves the theorem for \(r\ge4,s\ge3\). Complementation swaps the parameters and preserves the obstruction (it exchanges \(P_5,\overline{P_5}\), while \(P_4,C_5\) are self-complementary), giving \(r=3,s\ge4\).

## 3. The smallest witness and the two-parameter boundary

For \(r=s=3\) force the differences \(3,4,6,7\) on ten vertices as above, and add the sole extra edge \(\{3,8\}\). The chosen path is \((0,3,8,5)\). In the order \(1,2,4,6,7,9\), the six outside neighborhoods on this path, encoded in its displayed order, are
\[
0011,\quad0011,\quad1010,\quad1100,\quad1100,\quad0101 .
\]
Each adds exactly two edges, making five edges on the five vertices, whereas \(P_5\) and its complement have four and six. None adds the pattern \(1001\) needed for \(C_5\). In contrast \((0,3,8,1)\) is another induced \(P_4\) overlapping in three vertices, illustrating why the partner theorem does not imply the assertion on the problem page. The five even residues induce \(C_5\) elsewhere, so this graph is not minimally imperfect.

For \(r=2\), the complement \(H\) of a partitionable \(G\) has order \(2s+1\), and every \(H-x\) is bipartite by the two clique classes of \(G-x\). Every stable set of \(H\) has size at most \(s\), by the other partition and a deletion outside the stable set (the complement has edges since \(G\) has stable pairs). So \(H\) itself cannot be bipartite. An odd cycle must span \(H\), and can have no chord since a chord would make a proper odd cycle. Thus \(H\) is an odd cycle. The same argument after complementation treats \(s=2\). In an odd cycle of length at least seven, an induced \(P_4\) is four consecutive vertices and extends at an end to an induced \(P_5\). The complement then gives the complementary statement. If the degenerate parameters one are allowed by convention, the only resulting graphs beyond two vertices are complete or empty, so there is no induced \(P_4\).

**Priority judgment.** Targeted exact-phrase searches for Problem 3.3, its \(C_5\) variant, and the CGPW/partner precedents found the original problem and the known partitionability mechanism, but no explicit prior conclusion excluding all these induced enlargements. The ten-vertex host family is explicitly old. No assertion about the already-proved Strong Perfect Graph Theorem or a new obstruction to it is made.
