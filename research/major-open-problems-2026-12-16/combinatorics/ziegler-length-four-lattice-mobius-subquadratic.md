# A subquadratic Möbius bound for lattices of length at most four

Research manuscript. Not externally refereed.

**Theorem.** Let \(L\) be a finite lattice with \(n+2\) elements, whose longest chain has at most four strict steps. Then
\[
 -O((1+n)^{3/2})\leq \mu_L(0,1)\leq O((1+n)^{11/6}).
\]
In fact the reduced Betti numbers of the order complex of \(L-\{0,1\}\), over any field, satisfy \(\widetilde b_1=O((1+n)^{3/2})\) and \(\widetilde b_2=O((1+n)^{11/6})\). The implicit constants are absolute. No grading, atomicity or semimodularity hypothesis is required.

[Ziegler, *Posets with maximal Möbius function* (1991), §5, author preprint pp.19–21](https://www.mi.fu-berlin.de/math/groups/discgeom/ziegler/Preprintfiles/014PREPRINT.pdf#page=19), [journal DOI](https://doi.org/10.1016/0097-3165(91)90033-D), cites Stanley's original extremal question and conjectures \(o(n^2)\) without a length restriction (Conjecture 5.3(2)). His stronger length-dependent conjecture predicts \(O(n^{3/2})\) for length at most four, which is not established here; his Proposition 5.4 and Corollary 5.5 settle the order for length at most three. The projective subspace lattice in dimension four has \(\Theta(q^4)\) elements and Möbius number \(q^6\), so exponent \(3/2\) is necessary. Ziegler credits Edelman–Kahn for a quasipolynomial unrestricted upper bound. [Meshulam, *On the Homological Dimension of Lattices* (2008 preprint), Corollary 1.2 and Conjecture 1.3, p.2](https://meshulam.net.technion.ac.il/files/2021/05/orde211_final.pdf#page=2) gives an unrestricted quasipolynomial bound on the sum of Betti numbers and poses a sharper unrestricted individual-degree extremal conjecture. This note gives a restricted-length polynomial improvement, not a resolution of either unrestricted conjecture. A focused search for the length-four Möbius and Betti bounds did not locate a previous same-scope estimate.

## 1. Incidence rectangles

Among the \(n\) proper elements, let \(P\) consist of atoms that are not coatoms, \(H\) of coatoms that are not atoms, and \(J\) of those that are neither. An element that is both is isolated in the proper poset. A \(j\in J\) has at least one proper atom below and proper coatom above. Two elements of \(J\) cannot be comparable: placing the lower one above an atom and the upper one below a coatom would give five strict steps from \(0\) to \(1\). Write \(P_j=\{p\in P:p<j\}\), \(H_j=\{h\in H:j<h\}\), and \(Q_j=P_j\times H_j\).

For distinct \(j,j'\), at most one atom lies below both, since the join of any two distinct atoms below \(j\) must be \(j\) itself (a smaller join would be proper, neither atom nor coatom, and comparable with \(j\)). Dually at most one coatom is above both. Thus \(Q_j,Q_{j'}\) share at most one cell. Let \(G\) be the bipartite comparability graph on \(P,H\). Every four-cycle of \(G\) lies in a unique \(Q_j\): the join of its two atoms lies strictly below both coatoms and strictly above both atoms, hence is the required \(j\), and any middle element in that four-cycle is this join. In particular edges lying in no \(Q_j\) form a \(C_4\)-free graph.

Let \(k(p,h)=\#\{j:(p,h)\in Q_j\}\), \(R=\sum_{p,h}(k(p,h)-1)_+\), and let \(E_0\) count comparability edges in no rectangle. No proper chain has four elements, so the alternating-chain formula for the Möbius number gives exactly
\[
 \mu_L(0,1)=n-1-\sum_j |P_j|-\sum_j |H_j|-E_0+R.
 \tag{1}
\]
Indeed, the pair and triple counts contributed at \((p,h)\) differ by \(k(p,h)-1_{\{p<h\}}\). Each atom–middle and middle–coatom incidence graph is \(C_4\)-free by the at-most-one shared-neighbor properties. The elementary \(C_4\)-free edge bound therefore makes the three negative terms in (1) \(O((1+n)^{3/2})\). This also covers shorter or ungraded lattices, with isolated atom–coatoms counted only in \(n\).

## 2. Bound the total excess

For a dyadic integer \(K\ge2\), let \(G_K\subseteq G\) be the graph of cells with \(K\le k(p,h)<2K\), and \(e_K=|E(G_K)|\). For any fixed \(j\),
\[
 \sum_{(p,h)\in Q_j}(k(p,h)-1)
 =\sum_{j'\ne j}|Q_j\cap Q_{j'}|\le n.
 \tag{2}
\]
So \(e_{K,j}:=|E(G_K)\cap Q_j|\le 2n/K\), while \(\sum_j e_{K,j}<2K e_K\). Every \(C_4\) of \(G_K\) belongs to one rectangle; in each rectangle a cycle is specified by a pair of its opposite edges (indeed, it is specified twice by such pairs). Thus
\[
 \#C_4(G_K)\ \le \sum_j e_{K,j}^2\ \le 4n e_K.
\]
A bipartite graph with parts of size at most \(n\) and \(e\ge C n^{3/2}\) edges has \(\Omega(e^4/n^4)\) four-cycles: apply Cauchy–Schwarz first to degrees to count same-part endpoint pairs of two-edge paths, then to their common-neighbor counts. More explicitly, \(\sum_h\binom{\deg h}{2}\ge e^2/(4n)\) when \(e\ge2n\); for \(e\ge 3n^{3/2}\) this exceeds twice the number of row pairs, and the same binomial inequality on row-pair common-neighbor counts gives the four-cycle bound. This also proves the \(C_4\)-free edge bound used above. Consequently \(e_K=O(n^{5/3})\) for every \(K\), including classes below the threshold.

Also \(\sum_{p,h}\binom{k(p,h)}2=\sum_{j<j'}|Q_j\cap Q_{j'}|\le n^2/2\), which yields \(K e_K=O(n^2/K)\). Summing the two bounds,
\[
 R\le \sum_{K=2,4,8,\ldots}2K e_K
 \le C\sum_{K=2,4,8,\ldots}\min\{K n^{5/3},n^2/K\}
 =O(n^{11/6}).
\]
The two geometric sums meet at \(K\) of order \(n^{1/6}\); there is no logarithmic factor. This proves the Möbius assertion.

## 3. Homology companion

Let \(X=\Delta(L-\{0,1\})\), and include in the graph \(G\) the isolated atom–coatoms. Then \(X\) is obtained from \(G\) by attaching, for each \(j\in J\), a cone on the complete bipartite subgraph with edges \(Q_j\). Its base is connected. These cones meet only in their bases, so the relative chain complex for \((X,G)\) splits over \(j\). In degree two this identifies \(H_2(X,G)\) with the direct sum of the cycle spaces of the rectangle graphs. Since \(H_2(G)=0\), \(H_2(X)\) injects into that direct sum with image the kernel of the sum of the inclusions into the cycle space of \(G\), by the long exact sequence. On the full direct sum of rectangle edge spaces the analogous sum map has kernel dimension precisely \(R\): each edge with multiplicity \(k>0\) gives one addition map on \(k\) coordinates. Restricting to the cycle spaces cannot enlarge the kernel, so \(b_2(X)\le R\).

The connected bases also give \(H_1(X,G)=0\), so \(H_1(G)\) surjects onto \(H_1(X)\). Every four-cycle of \(G\) bounds in its covering cone. Greedily delete one edge from each four-cycle still present, to obtain a \(C_4\)-free graph \(G'\). At each deletion any cycle can remove its coefficient on the deleted edge by adding a scalar multiple of the corresponding oriented four-cycle, without changing its class in \(H_1(X)\). Iterating, \(H_1(G')\) still surjects onto \(H_1(X)\). Thus \(b_1(X)\le |E(G')|=O((1+n)^{3/2})\), over the same arbitrary coefficient field.
