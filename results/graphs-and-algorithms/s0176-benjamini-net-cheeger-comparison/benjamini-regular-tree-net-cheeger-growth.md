# Sharp Cheeger growth for arbitrary maximal nets of regular trees

Research draft, 18 December 2026. Independently checked internally; not externally peer reviewed.

**Original target and scope.** Benjamini, [*Coarse Geometry and Randomness*, Saint-Flour 2011 lectures, published 2013](https://link.springer.com/book/10.1007/978-3-319-02576-6), [Open Problem 1.72, author PDF p. 15](https://www.wisdom.weizmann.ac.il/~itai/stflouraug24.pdf#page=15), asks for a scale-uniform lower bound for graph nets and specifically predicts that the infimum of the Cheeger constants of the nets of a regular tree grows quickly with the scale. The regular-tree assertion holds with an exact exponential rate. Also, the comparison in Open Problem 1.69 follows for regular trees. This note does not address the first, arbitrary bounded-degree graph clause of 1.72. A targeted search by the problem number and by tree-net isoperimetry did not locate the quantitative assertion proved here.

For an infinite graph \(G\) write \(h(G)=\inf_{0<|S|<\infty}|\partial_G S|/|S|\), where \(\partial_G S\) is the outer **vertex** boundary, as in Benjamini's [§1.1](https://www.wisdom.weizmann.ac.il/~itai/stflouraug24.pdf#page=5). Let \(T_d\) be the infinite \(d\)-regular tree, \(d\ge3\), and put \(b=d-1\). For an integer \(k\ge1\), let \(N\) be any inclusion-maximal set of vertices of \(T_d\) with distinct points at distance at least \(k\). Let \(G(N,k)\) have vertex set \(N\), joining two distinct points exactly when their tree distance is at most \(2k\), as in [§1.8](https://www.wisdom.weizmann.ac.il/~itai/stflouraug24.pdf#page=14).

**Theorem.** For every such \(N\),
\[
 h(G(N,k))\ge b^{\lfloor k/2\rfloor+1}-1 .
\]
For every \(k\ge2\) there is such an \(N\) with
\[
 h(G(N,k))\le d\,b^{\lceil k/2\rceil}.
\]
Thus, if \(I_d(k)=\inf_N h(G(N,k))\), then \(I_d(k)\asymp_d b^{k/2}\), and \(k^{-1}\log I_d(k)\to \tfrac12\log(d-1)\). In particular the lower bound holds simultaneously for all maximal nets, without any random or invariant choice of a net.

## 1. Universal expansion lower bound

Orient the tree toward a fixed end. Each vertex has one parent toward the end and \(b\) children away from the end, and its descendants at depth \(k\) form a set of \(b^k\) vertices. Maximality implies that every tree vertex is within \(k-1\) of some point of \(N\). For each \(s\in N\) and each descendant \(x\) of \(s\) at depth \(k\), choose one such point \(v\). It is not \(s\), and it lies strictly below \(s\), since a path from \(x\) to any vertex outside the descendant subtree of \(s\) goes through \(s\). The tree separation and triangle inequality give \(k\le \ell=d_{T_d}(s,v)\le2k-1\), so \(v\) is adjacent to \(s\) in \(G(N,k)\).

For fixed \(v\) at depth \(\ell\), let \(a\) be the length of the common initial part of the paths from \(s\) to \(v\) and \(x\). Then \(k+\ell-2a=d_{T_d}(x,v)\le k-1\), so \(a\ge\lceil(\ell+1)/2\rceil\ge\lfloor k/2\rfloor+1\). Therefore any fixed \(v\) covers at most \(b^{k-\lfloor k/2\rfloor-1}\) of the \(b^k\) possible \(x\)'s. At least \(D=b^{\lfloor k/2\rfloor+1}\) distinct net points \(v\) are chosen for every \(s\).

These chosen successor sets are disjoint as \(s\) ranges over \(N\). Indeed, if \(s,s'\) had a common chosen successor \(v\), both would lie on its unique ancestor ray, at distances in \([k,2k-1]\) from \(v\). Distinct \(s,s'\) would then be at distance at most \(k-1\), which violates separation. For any nonempty finite \(S\subset N\), the successor union thus contains at least \(D|S|\) vertices, of which at most \(|S|\) are in \(S\). The others are in \(\partial_{G(N,k)} S\), proving the bound. This proof includes \(k=1\). The same elementary counting of children gives \(h(T_d)\ge b-1\), and balls show equality by their geometric-sum cardinalities. Consequently \(h(G(N,k))\ge h(T_d)\) for every \(k\), as asked by 1.69 in the regular-tree case.

## 2. A net with a matching-order singleton boundary

Now root the tree at an ordinary vertex \(o\). Depth denotes distance from \(o\), and there are \(d\,b^{a-1}\) vertices at depth \(a\ge1\). Fix \(k\ge2\). Start a separated set with \(o\) and the following two finite layers of centers.

- Set \(A_0=\lceil k/2\rceil+1\), and \(L_0=k\) for even \(k\), \(L_0=k+1\) for odd \(k\). For each vertex at depth \(A_0\), choose one descendant at depth \(L_0\) as an inner center (a vertex can be its own descendant at the same depth).
- Set \(A_1=\lceil(3k+3)/2\rceil\), \(L_1=2k+1\). For each vertex at depth \(A_1\), choose one descendant at depth \(L_1\) as an outer center.

These depths obey \(A_i\le L_i\). The common ancestor of two different centers in layer \(i\) has depth at most \(A_i-1\), so their distance is at least \(2(L_i-A_i+1)\ge k\). For layer 0 this quantity is \(k\) when \(k\) is even and \(k+1\) when \(k\) is odd; the same is true for layer 1. The distance between the layers is at least \(L_1-L_0\ge k\), and all centers are at depth at least \(k\), so the preliminary set is \(k\)-separated.

All vertices of depth \(j\le2k\) are already within \(k-1\) of that set. For \(j\le k-1\) use \(o\). For \(j=k,k+1\), the inner center in the same depth-\(A_0\) subtree has distance at most \(j+L_0-2A_0\le k-1\). For \(k+2\le j\le2k\), put \(a(j)=\lceil(j+k+2)/2\rceil\). The inequalities \(a(j)\le j\) and \(a(j)\le A_1\) follow from the bounds on \(j\). Choose an outer center whose path shares the first \(\min(j,A_1)\) edges of the path to the vertex; if \(j<A_1\), take any depth-\(A_1\) descendant of that vertex. Its distance is at most \(j+L_1-2a(j)\le k-1\). This last range is empty when \(k=2\), harmlessly.

Extend the preliminary separated set to a maximal one by enumerating the tree vertices and adding each eligible vertex. None of the new net points lies within \(2k\) of \(o\), because all vertices there were already covered within \(k-1\). Exactly the inner centers are adjacent to \(o\) in the net graph, since their depths are at most \(2k\) while the outer depth is \(2k+1\). Using the singleton \(\{o\}\) in the Cheeger infimum gives the asserted upper bound \(d\,b^{A_0-1}\).
