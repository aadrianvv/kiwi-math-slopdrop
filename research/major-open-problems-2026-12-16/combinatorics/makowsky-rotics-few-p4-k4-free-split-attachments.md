# Bounded clique-width for \(K_4\)-free graphs with few \(P_4\)'s

**Theorem.** For every integer \(q\ge8\), the \(K_4\)-free \((q,q-2)\)-graphs have bounded clique-width, as do their complements. There is no degree or biclique exclusion. This is a further subclass of [Makowsky–Rotics (1999), Problem 1.5](https://doi.org/10.1142/S0129054199000241), not the unrestricted problem. The [triangle-free proof](makowsky-rotics-few-p4-triangle-free-components.md) gave the stronger linear bound in that narrower class.

Every \(q\)-vertex set of a \((q,q-2)\)-graph supports at most \(q-2\) induced four-vertex paths. Our recurring forbidden count is \(2(q-4)>q-2\). We work with cut ranks over \(\mathbf F_2\) and use the standard equivalence between bounded rank-width and bounded clique-width.

## 1. An induced biclique and its four outside types

Fix \(s=2q\). Graphs with no induced \(K_{s,s}\) already have bounded pathwidth by the [weakly sparse pathwidth result](makowsky-rotics-few-p4-sparse-pathwidth-and-line-graphs.md), taking the clique exclusion to be \(K_4\). Otherwise extend an induced \(K_{s,s}\) to an inclusion-maximal induced complete bipartite graph, with stable parts \(A,B\), each of size at least \(s\).

If an outside vertex \(x\) is mixed on \(B\) (both a neighbour and a nonneighbour) and misses two vertices \(a,a'\) in \(A\), choose \(q-3\) vertices in \(B\) consisting of one of one status and \(q-4\) of the other. The choices exist by \(|B|\ge2q\). For each neighbour \(b\) and nonneighbour \(c\) in this selection, \(x-b-a-c\) and \(x-b-a'-c\) are different induced \(P_4\)'s. This is forbidden. Therefore mixed incidence on \(B\) implies at most one nonneighbour on \(A\), and the reverse holds by symmetry. A vertex cannot touch just one side: it could not be mixed there by this implication, and if complete it would extend the maximal biclique.

The exterior vertices thus partition into the following four sets:
* \(Z\), anticomplete to \(A\cup B\);
* \(U\), with at most one nonneighbour in each of \(A,B\);
* \(X\), complete to \(A\), touching \(B\), and having at least two nonneighbours in \(B\);
* \(Y\), symmetrically complete to \(B\), touching \(A\), and having at least two nonneighbours in \(A\).

Indeed if a vertex touching both sides misses at least two vertices on one side, the other side cannot be mixed and so is complete. Write \(W=A\cup B\cup X\cup Y\).

The set \(U\) is independent: an adjacent pair in \(U\) has a common neighbour in each of \(A,B\), giving a \(K_4\). Both \(G[X\cup B]\) and \(G[Y\cup A]\) are triangle-free, since they are complete to the other anchor part and a triangle together with any vertex there would be a \(K_4\). Also \(X,Y\) are anticomplete: for an edge \(xy\) choose a neighbour of \(y\) in \(A\) and a neighbour of \(x\) in \(B\); they give the other vertices of a \(K_4\). The three remaining cross rectangles between \(X\cup B\) and \(Y\cup A\) are complete by construction. Thus \(G[W]\) has bounded clique-width, by the triangle-free theorem in the link above and these uniform joins. To retain any of the four roles in an expression for one of the triangle-free pieces, refine its labels by the fixed part and perform each old join and relabelling on the corresponding refined labels.

The sets \(Z,W\) are anticomplete. For \(x\in X\) and \(z\in Z\) with \(xz\) an edge, take two nonneighbours \(b,b'\) of \(x\) in \(B\), and \(q-4\) vertices \(a\in A\). This gives \(2(q-4)\) different induced paths \(z-x-a-b\) and \(z-x-a-b'\). The case \(Y\) is the same, and \(Z\) misses \(A,B\) by definition.

## 2. At most a rank-one attachment to one side

We first note an anchor property for every exterior-to-\(U\) mixed vertex \(w\): one of the large stable parts \(A,B\) contains at most one neighbour of \(w\). This is automatic for \(w\in A\cup B\) (use its own stable part) or \(w\in Z\). For \(w\in X\), if it has a neighbour \(u\in U\), then \(w,u\) share a neighbour in \(A\); any shared neighbour in \(B\) would make a \(K_4\). Since \(u\) misses at most one vertex in \(B\), \(w\) has at most one neighbour there. Use the reverse argument for \(Y\).

If \(|U|\ge3\) then \(U\) is an ordinary stable module. To prove this, suppose there is a vertex \(w\) mixed on \(U\), and choose three vertices of \(U\) on which its incidence is mixed. In the large part from the anchor property, take \(q-4\) vertices adjacent to all three and missing \(w\), excluding \(w\) itself if necessary. This is possible since each of the three misses at most one vertex per part. For each anchor vertex \(a\) there are two pairs \(u,v\) of the three for which \(w-u-a-v\) is an induced \(P_4\) with \(u\) the neighbour of \(w\) in the pair. This is forbidden on the \(1+3+(q-4)\) chosen vertices. Thus all exterior vertices are uniform on the stable set \(U\).

Suppose now that \(|U|=2\), say \(U=\{u,v\}\). If some \(z\in Z\) is mixed on \(U\), then no \(w\in W\) is mixed on \(U\). Otherwise use \(q-4\) common neighbours of \(u,v\) in the large part from the anchor property for \(w\), excluding its at most one neighbour and \(w\) itself if necessary. The chosen anchors also miss \(z\). Each gives one induced path from \(w\) through \(u,v\) and one from \(z\) through \(u,v\), with the unique appropriate orientation for each. These use four different vertices per path and count separately, irrespective of any edge \(wz\). The chosen \(q\) vertices give \(2(q-4)\) paths. Consequently, when \(|U|=2\), either \(u,v\) have identical adjacency into \(Z\), or they have identical adjacency into \(W\).

## 3. Induced markers and rank-width induction

We recall the elementary rank-one cut rule. If \(D,E\) partition a graph and their cross matrix has rank one, choose an edge \(de\) across it. The two induced marker graphs are \(G[D\cup\{e\}]\) and \(G[E\cup\{d\}]\). Their rank-decomposition trees can be joined at the positions of their respective marker leaves (remove the leaves and join their neighbours). No internal cut rank grows: the marker column or row is replaced by repeated copies of that same vector and zeros on the full opposite side, since the rank-one matrix has just the one nonzero row and column type. The joining cut has rank one. Thus the original rank-width is bounded by the maximum of one and the two marker rank-widths. A rank-zero cut is just a disjoint union. These rules also apply when a side is a single vertex.

Choose a fixed bound at least one covering the sparse base of Section 1 and the width of every \(G[W]\) after adding up to three arbitrary vertices. The latter bound exists by the bound on \(W\) in Section 1; each extra vertex raises rank-width by at most one (attach it as a new leaf, adding at most a row or column at each old cut). Induct on graph order.

* If \(U\) is a stable module of size at least three, its cut to the exterior has rank at most one. For a nonzero cut the \(U\)-side marker graph is a star, and the exterior-side graph is the smaller induced graph with only one representative of \(U\) retained. If the cut is zero, use disjoint union. Both are bounded by the chosen constant.
* If \(|U|\le2\) and all vertices in \(Z\) are uniform on \(U\), use the cut \(W\cup U\,|\,Z\). This also covers \(|U|=0,1\). Since \(W,Z\) are anticomplete, the rank is at most one. The \(W\cup U\)-side torso has at most three added vertices over \(W\), and the other torso is a strictly smaller induced graph. A zero cut or empty \(Z\) causes no difficulty.
* In the remaining case \(|U|=2\) and a vertex of \(Z\) distinguishes its members. By Section 2 all \(W\)-vertices are uniform on \(U\). Use \(W\,|\,Z\cup U\), again a cut of rank at most one. Its \(W\)-side torso adds at most one vertex, and the other torso is a strictly smaller induced graph.

The inherited few-\(P_4\) and \(K_4\)-free assumptions license every smaller application, since all marker torsos on the inductive side were induced subgraphs. This proves bounded rank-width and hence clique-width. Complementation changes each cut matrix by an all-one matrix, so it increases rank-width by at most one; it also preserves induced \(P_4\) counts. This proves the claimed complementary scope.

The argument uses exact rank-one splits, not a recurrence with additive losses at successive bicliques. Targeted searches did not locate this critical local-count result for \(K_4\)-free graphs. No higher-clique or linear-width bound is claimed by this companion.
