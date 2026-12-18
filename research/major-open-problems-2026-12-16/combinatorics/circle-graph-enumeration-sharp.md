# Sharp asymptotic enumeration of circle graphs

Let \(U_n\) be the number of isomorphism classes of circle graphs on \(n\) vertices, and \(L_n\) the number of circle graphs on the labelled vertex set \([n]\). These count graphs, not chord diagrams. Put \(m_n=(2n-1)!!\).

**Theorem.**
\[
\boxed{\displaystyle
 U_n\sim \frac{e^{-3/2}}{4n}\,m_n,\qquad
 L_n\sim \frac{e^{-2}}{4n}\,n!\,m_n.}
\tag{1}
\]
In particular the density in the uniform labelled graph model is asymptotic to \(e^{-2}(2n)!/(4n\,2^{n+\binom n2})\). The labelled equivalent is not \(n!\) times the unlabelled one.

**Sources and scope.** [Goodenough's 2021 question](https://math.stackexchange.com/questions/4302066/asymptotic-density-of-circle-graphs) asks for the asymptotic density; Lavrov's answer already shows it tends to zero by a chord-diagram bound. [Bassino, Bouvel, Féray, Gerin and Pierrot, *Dense and nondense limits for uniform random intersection graphs*, §5](https://arxiv.org/pdf/2402.06394#page=18) (preprint 2024, EJP 2026) prove the graphon limit and supply order-of-magnitude bounds for the unlabelled count. Their Proposition 5.5, Lemma 5.7 and Proposition 5.12 are used here. Their Lemma 5.10 gives the joint Poisson input; §2 below rederives it with the spacing condition needed for the surgery. [Khruzin, *Enumeration of chord diagrams*](https://arxiv.org/abs/math/0008209) counts diagrams modulo rotations and reflections, not the generally smaller set of their intersection graphs. The new step is the exact count of all representations of the typical graph from its split-prime core and local decorations, then reciprocal weighting. Focused searches for sharp equivalents of either graph count, including the current comparison repositories, did not find them.

## 1. Two tools for the indexed-matching model

Use the \(2n\) cyclically indexed endpoints as a fixed regular polygon and let \(M_n\) be a uniform perfect matching of them. Chords cross if their endpoints alternate. The graph of a matching has one vertex per chord. For a graph isomorphism class \(G\), let \(R(G)\) count indexed matchings whose graph belongs to \(G\), and let \(a(G)=|\operatorname{Aut}(G)|\). For the random graph class \(G=G(M_n)\) we have the exact equalities
\[
 \frac{4n U_n}{m_n}=\mathbb E\frac{4n}{R(G)},\qquad
 \frac{4n L_n}{n!m_n}=\mathbb E\frac{4n}{R(G)a(G)}.
\tag{2}
\]
In fact the sampling probability is \(R(G)/m_n\), and the class has \(n!/a(G)\) labelled copies. Equivalently, a fixed labelled copy has precisely \(R(G)a(G)\) realizations by indexed *chord-labelled* matchings.

The fraction of indexed matchings fixed by any nonidentity dihedral map decays faster than \(n^{-A}\) for every constant \(A\). Here is a direct bound (cf. Bassino et al., proof of Proposition 5.14). A rotation of order \(d\ge2\) has \(k=2n/d\) orbits of size \(d\); a reflection consists of size-two orbits and possibly two fixed points. If there are two fixed points they must be paired with each other in an invariant matching; discard them and put \(d=2\) for the remaining orbits. The partner involution commutes with the map. It pairs two distinct size-\(d\) orbits by one of \(d\) cyclic shifts, or pairs a size-\(d\) orbit to itself in at most one way (antipodes, when \(d\) is even). Thus the number fixed by the map is at most
\[
 \sum_{j=0}^{\lfloor k/2\rfloor}\binom{k}{2j}(2j-1)!!\,d^j
 \ \le\ 2^k(kd)^{k/2}\ \le\ 2^n(2n)^{n/2},
\]
with the empty pairing counted as one. Sum over at most \(4n\) maps and use \(m_n\ge n!\). In particular each of the integrands in (2) is at most one on asymmetric matchings, since their dihedral orbit contains \(4n\) distinct representatives; the entire contribution of symmetric matchings is \(o(1)\) even with the crude bound \(4n\). It follows as well that \(U_n=O(m_n/n)\) and \(L_n\le n!U_n\). The classes with an isolated vertex therefore contribute negligibly in both normalized counts in (2): the unlabelled ones are counted by \(U_{n-1}\) (remove one isolate), and the labelled ones number at most \(n L_{n-1}\). Here \(m_{n-1}/m_n=(2n-1)^{-1}\).

A four-arc cut is a partition of the cyclic order into four successive, possibly empty, intervals such that every chord has both ends in one of the two unions of opposite intervals. A graph split here permits an empty cut-set, and otherwise its cut-set is a complete bipartite graph on subsets of the two sides. We use two facts of Bassino et al.: existence of a four-arc cut with at least two chords on each side is equivalent to the graph having a split with at least two vertices on each side (Proposition 5.5); the probability of a four-arc cut with at least three chords on each side is \(O(1/n)\) (Lemma 5.7, after naming the arc containing position 1 as their \(C_1\)). A graph without such nontrivial splits is split-prime. A split-prime circle graph of order at least five has a unique circle representation up to rotation and reflection, even with the vertex names fixed. This is the corollary of [Gabor, Supowit and Hsu, *Recognizing circle graphs in polynomial time*, §8](https://www.cs.princeton.edu/techreports/1986/059.pdf), where the equivalence in §3 is defined on the circular double occurrence word of vertex names. See also [Klavík–Zeman, §5.5](https://arxiv.org/pdf/1407.2136#page=20) and the [published JACM article](https://doi.org/10.1145/65950.65951) for the corresponding representation theory. Klavík–Zeman give the consequence that every automorphism of a prime graph acts by a dihedral symmetry of its diagram. In particular an asymmetric split-prime matching has an asymmetric intersection graph.

## 2. Local records, their joint law, and separation

Write \(N=2n\), and read starts and endpoints modulo \(N\). We use the following local records:
- \(X\): a chord joining \(i,i+1\). Record its block \((i,i+1)\).
- \(Y\): a chord joining \(i,i+2\). Record its block \((i,i+1,i+2)\) and the singleton block at the partner of \(i+1\). The short chord is a leaf in the intersection graph, and the other recorded chord is its parent.
- \(Z\): two disjoint consecutive pairs \((i,i+1),(j,j+1)\) matched to one another. Record the unordered pair of blocks and the matching between them. The two chords are twins, adjacent or not according to the matching.

Let \(X_n,Y_n,Z_n\) count these records (with the completed partner and orientation unique when present). The starting positions of **all** record blocks, including the two blocks of any one record, are pairwise at cyclic distance greater than 10 with probability \(1-O(1/n)\). Also
\[
 (X_n,Y_n,Z_n)\ \Longrightarrow\ (X,Y,Z),\qquad
 X,Y,Z\ \text{independent }\operatorname{Poisson}(1).
\tag{3}
\]
Here are details of the overlap estimate and moment argument. Consider an ordered tuple with prescribed fixed multiplicities \(r,s,t\) of the three types, allowing only distinct records of each type. If all its recorded edges are consistent, they are a union of \(e\) distinct forced chords. The probability that these are all present is
\[
 [(N-1)(N-3)\cdots(N-2e+1)]^{-1}.
\]
Group the block starts by the connected components of the relation joining starts at circular distance at most 10. If there are \(b\) groups, there are \(O_{r,s,t}(N^b)\) placements: each group has one free starting point, and all its other starts have offsets bounded in terms of the fixed tuple length. Different groups use disjoint endpoint positions, since blocks have length at most three. Form a multigraph with one vertex per group and one edge per distinct forced chord, including loops. Degree counts the distinct forced endpoints in the group.

Every degree-one group consists of a remote singleton of a \(Y\) record (possibly requested by more than one record). Its sole edge joins it to a group containing the full \(Y\) triple, and therefore to a group of degree at least three with a loop. A degree-at-least-three group with \(l\) degree-one neighbours has degree at least \(l+2\): if \(l>0\) the \(l\) incident edges plus the short loop supply that bound, and if \(l=0\) the bound is strict. The degree sum gives \(e\ge b\). In equality each high-degree group must have exactly \(l+2\) endpoints and \(l>0\). All the \(Y\) records at its degree-one neighbours must then use the same short loop, because the only endpoints besides the \(l\) parent endpoints are its two endpoints. A short loop has just one midpoint, so \(l=1\), and this entire component is one \(Y\) record. No other record uses those two chords: the short edge skips one endpoint, the parent is remote, and there are not two chords between the two groups. The remaining groups have degree two, and use only \(X\) and \(Z\) records. An \(X\) loop exhausts its group; a \(Z\) pair exhausts two distinct groups and gives two parallel edges between them. A recorded adjacent block is uniquely determined by those endpoints, so each such component is just one record. Consequently equality \(e=b\) implies that every distinct block start is separated from all the others, and no two blocks (even from different records) coincide. Conversely separated tuples give equality. Thus nonseparated tuples contribute \(O_{r,s,t}(1/N)\).

For separated tuples there are \(N^r(N^2)^s(2\binom{N}{2})^t(1+O_{r,s,t}(1/N))\) choices: deleting finite-width proximity violations loses one free start, and the last factor includes the two possible matchings between each two blocks. All have \(r+2s+2t\) forced edges. This proves that every mixed factorial moment tends to 1, giving (3) by the factorial-moment criterion (the limit Poisson law is moment-determinate). Taking the nonseparated bounds with tuple length one and two and summing the finitely many type choices gives the asserted \(O(1/n)\) probability of any spacing failure.

## 3. The split-prime core

Fix a constant \(K\) and restrict to matchings with \(X_n=0\), \(Y_n+Z_n\le K\), the separation above, and no four-arc cut with at least three chords on both sides. Delete the short chord of each \(Y\) record and one of the two chords of each \(Z\) record; choose a deterministic representative in the latter case. Let \(D\) be the resulting cyclic matching, defining a graph \(H\) on \(m=n-Y_n-Z_n\) vertices. The blocks of these records are disjoint and contain all endpoints of their specified chords; in particular no parent is used by two records. Each original endpoint block compresses to a single surviving endpoint. The designated parent endpoints of distinct decorations, and the two marked endpoints of the same decorated chord, are separated by unchanged endpoints wherever the original blocks are distinct.

Suppose \(D\) had a four-arc cut with at least two chords on both sides. Expand each parent endpoint into its original consecutive block within the same arc. This produces a four-arc cut in the original diagram: both newly restored pendant endpoints were around one parent endpoint, and restored twin chords always have their two ends grouped with those of their surviving twin. If both sides have at least three chords after expansion, this contradicts the large-cut prohibition. Otherwise a two-chord side after expansion must consist of two wholly undecorated surviving chords. Its four endpoints occupy the two opposite intervals in sizes \(4+0,\ 3+1,\) or \(2+2\), up to order. In \(4+0\) at least one of its chords is adjacent or skips a single point; in \(3+1\) the pair within the triple is adjacent or skips a single point, and in the latter case the other chord contains the midpoint and is its record parent; in \(2+2\) we have either an adjacent chord or a \(Z\) pair. In \(4+0\), a skipped point is likewise matched inside the same side. Thus the two chords cannot both have been undecorated, since all \(X\) are absent and all \(Y,Z\) records were stripped. This proves that \(D\) is indecomposable, so \(H\) is split-prime.

For fixed \(K\), we can further require that \(D\) be asymmetric with a loss \(o(1)\) in matching probability. In fact for any fixed matching \(D\) on \(2(n-d)\) endpoints, there are at most \(\binom{2n}{2d}(2d-1)!!\) indexed matchings from which it can arise by deleting \(d\) chords: the surviving positions inherit their index order, and the deleted endpoints can be paired in at most the stated number of ways. Sum this polynomial inflation bound for \(0\le d\le K\) over the superpolynomially rare symmetric \(D\)'s from §1, using \(m_{n-d}\le m_n\).

Call these matchings \(K\)-good. For fixed \(K\), among \(X_n=0,Y_n+Z_n\le K\) the probability lost by imposing the other goodness requirements is \(o(1)\). The graph \(H\) is connected, has minimum degree at least two, has no twins and has no cut vertex. These follow directly from split-primeness for \(m\ge5\). In fact a disconnected graph has a nontrivial split (take a component or a union if both sides have size at least two; if there is a singleton component one can put it with any other vertex). A leaf together with its neighbour gives a split, as does a twin pair. For a cut vertex \(v\), choose a proper union of components of \(H-v\) containing at least two vertices; the crossing edges have only \(v\) at the other side, also giving a split.

## 4. All representations of a good graph

For a \(K\)-good matching its graph \(G\) is obtained from \(H\) by attaching one leaf at each of \(y=Y_n\) distinct core vertices and by doubling \(z=Z_n\) other distinct core vertices into prescribed true or false twin pairs. These operations are graph-theoretically identifiable. The leaves are exactly the degree-one vertices because all core degrees are at least two. After deleting those leaves, two vertices covering different core vertices cannot be twins: a third core vertex distinguishes them because \(H\) has no twins. Thus the twin pairs are precisely the doubled vertices. Contracting them recovers \(H\), and every automorphism of \(G\) acts on the recovered \(H\), which is rigid. No leaf is attached to a doubled vertex and there is at most one at each parent, so precisely the independent swaps of the two vertices of each twin pair survive:
\[
 a(G)=2^z.
\tag{4}
\]
In particular \(G\) has no isolates. We next count the unlabelled diagram orbits representing this same \(G\), including diagrams not assumed at the start to be typical.

In any such diagram, delete all leaves and one designated chord from each of its identified twin pairs. This is a diagram of \(H\), so orient and align it with the fixed cyclic diagram \(D\). The absent chords can be placed only in the gaps between core endpoints. The following two observations are about their crossings with core chords alone.

*Leaf.* If the leaf is attached at \(v\), each of the two open arcs between its endpoints contains one endpoint of \(v\). Every other core chord lies wholly inside just one of these two arcs, since it does not cross the leaf. If the two groups of other core chords were both nonempty they would disconnect \(H-v\). So one arc contains only one core endpoint, an endpoint of \(v\). The leaf must wrap that endpoint in the two immediately neighbouring gaps. There are two choices.

*Twin.* If a new chord \(w\) duplicates \(v\), their four endpoints cut the circle into four intervals. On the two opposite unions of intervals, the XOR of the indicators of the two arcs for \(v,w\) is respectively zero and one; hence every other core chord has both its endpoints in one such union. If both groups of chords are nonempty, take one with at least two chords (there are at least four other core chords) as one side and put \(v\) with the other group. Across the two groups the only crossings are between the chords spanning the two intervals of their own group, and all such pairs cross because the four intervals alternate. The chord \(v\) meets either every spanning chord of the first group or none, and meets no chord wholly in one of its intervals. Thus adding \(v\) on the second side still gives a graph split, impossible. One opposite pair of intervals is therefore empty of core endpoints. If \(v,w\) alternate, those empty intervals put the two new endpoints immediately before both old ones, or immediately after both. If they do not alternate, the empty intervals must have mixed endpoints (\(v,w\) at their ends), because an empty interval between consecutive endpoints of \(v\) would make \(v\) isolated in \(H\). This gives the placements with a new endpoint immediately before one old endpoint and one immediately after the other. In either case, ignoring the names of the twins, this is simply a pair of two-point blocks in the slots of the two old endpoints. The crossing and noncrossing pairings of those blocks give exactly one unlabelled possibility for the prescribed twin type.

For the designated decoration vertices the candidate neighbouring gaps of distinct core slots are disjoint, by the separation of §3. Thus in any representation the displayed local replacements are consecutive blocks, and every choice is possible: any pendant wraps just one old endpoint and remains disjoint from other added chords; all crossings between doubled chords or with unaffected core chords are exactly the crossings determined by the original core slots. No choices of gap or endpoint order are left beyond those just listed. Collapse each consecutive replacement block to its core slot. This collapse does not depend on which twin was designated when ignoring its labels: the two endpoints within each pair are collapsed together. Likewise the leaf block and its chosen parent endpoint collapse together. Therefore an equivalence of two diagrams, or a dihedral symmetry of one diagram, induces a dihedral map of the compressed matching \(D\). It must be the identity since \(D\) is asymmetric. This distinguishes all \(2^y\) choices of wrapped core slots, and any diagram symmetry would have to fix every singleton core block. There are at least three for large \(n\) and fixed \(K\), while a nonidentity dihedral map fixes at most two indexed points. It follows that every one of these diagram orbits is free and that
\[
 R(G)=4n\,2^y .
\tag{5}
\]
This counts all representations of \(G\); in particular no additional realization from a different split, or symmetries arising from naming twins, has been dropped.

## 5. Reciprocal weighting

Outside \(K\)-good matchings, those with an isolate have negligible contribution to (2) by the count in §1. If there is no isolate then \(X_n=0\), and the rest of the exceptional contribution is bounded by \(\mathbb P(Y_n+Z_n>K)+o(1)\), since the weights are at most one except on the negligible symmetric matching event. On \(K\)-good matchings the weights in (2) are exactly \(2^{-Y_n}\) and \(2^{-Y_n-Z_n}\) by (4) and (5). At fixed \(K\) the conditions other than \(X_n=0,Y_n+Z_n\le K\) only cost \(o(1)\) in bounded expectations. Let \(n\to\infty\) and then \(K\to\infty\). Using (3) and \(\mathbb E\,2^{-\operatorname{Poisson}(1)}=e^{-1/2}\) gives
\[
 \lim_{n\to\infty}\mathbb E\frac{4n}{R(G)}
    =\mathbb P(X=0)\mathbb E 2^{-Y}= e^{-3/2},\qquad
 \lim_{n\to\infty}\mathbb E\frac{4n}{R(G)a(G)}
    =\mathbb P(X=0)\mathbb E 2^{-Y-Z}= e^{-2}.
\]
This is (1). The same bounded reweighting shows that almost all graphs in both counting models have the displayed connected split-prime-core form. Their numbers of leaves and twin pairs (after leaf deletion) have independent Poisson limits, with means \(1/2,1\) under uniform unlabelled sampling and \(1/2,1/2\) under uniform labelled sampling.