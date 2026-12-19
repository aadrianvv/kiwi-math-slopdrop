# Both of Aldous's \(n^{3/2}\) relaxation conjectures fail

For the uniform branch-rotation chain on rooted labeled \(n\)-cladograms and for the uniform diagonal-flip chain on convex \(n\)-gon triangulations, under the one-move-per-step conventions of [Aldous, *Mixing Times for the Branch-Rotation Chain on Cladograms (or the Triangulation Walk)*, p. 2](https://www.stat.berkeley.edu/~aldous/Research/OP/clad-mix.pdf#page=2), there is an absolute \(c>0\) such that
\[
                        \boxed{\quad \tau_{\rm rel}\ge c n^{3/2}\log n .\quad}
\]
This disproves BOTH printed \(O(n^{3/2})\) statements. No matching upper bound is claimed. Aldous dates the question to around 2000, with this [2003 compiled version, §4](https://www.stat.berkeley.edu/users/aldous/Research/OP/problems_old.pdf#page=9). The known \(n^{3/2}\) lower scale was already stated there. [Spade–Herbei–Kubatko (2014)](https://doi.org/10.1016/j.spl.2013.09.017) give an \(O(n^4)\) relaxation upper bound for rooted nearest-neighbor interchange. [Alev–Frishberg–Sarantis–Tetali (ICALP 2026), §1](https://drops.dagstuhl.de/storage/00lipics/lipics-vol374-icalp2026/html/LIPIcs.ICALP.2026.12/LIPIcs.ICALP.2026.12.html) explicitly still state the original triangulation conjecture and obtain a \(\widetilde O(n^2)\) upper bound, citing the earlier \(n^{3/2}\) lower scale. Focused searches for the logarithmic lower bound, quartet-based relaxation obstructions, and more recent resolutions did not locate the same result.

The obstruction is an effective series resistance across the possible lengths of the central edge of a marked quartet. A change of quartet topology is possible only when this length equals one. At level \(\ell\), downward moves have rate at most \(C\ell/n\), while stationary level masses are \(O(n^{-1/2})\). A logarithmic rather than linear interpolation across length levels consequently saves a logarithm in Dirichlet energy.

## 1. One-move normalizations and the quartet gate

A planted rooted labeled \(n\)-cladogram is an unrooted degree-three internal tree on \(n+1\) terminal labels, with the extra leaf \(0\) identifying the root stem. Its \(2n-1\) edges include this stem. In Aldous's branch rotation one of the \(2n-2\) nonstem edges is chosen, its descendant subtree detached and its old attachment vertex suppressed, and the subtree moved to one of the four possible edges neighboring the newly merged edge, each with probability \(1/4\) (missing alternatives mean holding). A genuine step is a nearest-neighbor interchange across one middle edge: before the move the two endpoints of that edge are the old attachment vertex and the endpoint of the merged edge shared with the new attachment edge. The four incident branches are unchanged, and are simply regrouped. For a specified middle edge there are at most four choices of detached side branch and at most two alternatives across the edge for each; in particular its chance of being the middle edge used in a step is at most \(C/n\). The moves are reversible for the uniform law: cutting the same branch in the result and attaching it back has the same elementary probability \(1/[4(2n-2)]\); this bijects forward and reverse elementary possibilities. In the triangulation chain the unchanged-size graph dual, completed by adding one leaf on each boundary side, is a plane binary tree with \(n\) leaves. A chosen diagonal, with probability \(1/(n-3)\), is flipped; this is a single interchange along its dual middle edge. Uniform reversibility is immediate.

In either tree choose four distinct marked terminal leaves. For an edge, cut it and record the bipartition it induces on the four labels. Write \(L\ge1\) for the number of edges splitting the marks two against two, and \(Q\) for that division. These \(L\) edges are exactly the path between the two branch points of the induced quartet, before suppressing degree-two vertices: every such edge induces the same division. A single nearest-neighbor interchange changes only the bipartition of its middle edge: every other edge separates the same leaf sets before and after the move. Hence \(|L'-L|\le1\). If \(L\) decreases, its middle edge was one of the \(L\) edges counted in \(L\), and \(Q\) is unchanged because at least one of the old type remains. If \(Q\) changes, the old and new middle edges must be the unique two-against-two edge in the two states, so \(L=L'=1\). In particular,
\[
            \mathbb P(L'=L-1\mid\text{current tree and marks})\le CL/n .       \tag{1}
\]
We only need the downward rate, not an upper bound on the number of pivots which can increase \(L\).

## 2. A uniform-tree length bound and the energy estimate

For a uniform unrooted labeled binary tree on \(m\ge4\) leaves with four fixed marks, denote the distribution of \(L\) by \(p_m(\ell)\). Every tree on \(m+1\) leaves is uniquely given by deleting the newest leaf, suppressing its attachment vertex, and recording the insertion edge in the tree on \(m\) leaves. There are \(2m-3\) choices for each such tree. Thus uniform insertion, starting with the uniform four-leaf tree, generates the uniform law. It increases \(L\) precisely if it hits one of the \(L\) central edges, so, with \(D=2m-3\),
\[
 p_{m+1}(\ell)=\frac{D-\ell}{D}p_m(\ell)+\frac{\ell-1}{D}p_m(\ell-1).
\]
The masses are nonincreasing for \(\ell\ge1\), initially obvious and preserved because
\[
 D[p_{m+1}(\ell)-p_{m+1}(\ell+1)]
 =(D-\ell-1)[p_m(\ell)-p_m(\ell+1)]
          +(\ell-1)[p_m(\ell-1)-p_m(\ell)] .
\]
The second term is zero at \(\ell=1\); the first coefficient is nonnegative wherever its term can be nonzero, since \(L\le m-3\). Consequently
\[
 \sup_{\ell\ge1}p_m(\ell)=p_m(1)
      =\prod_{j=4}^{m-1}\left(1-\frac1{2j-3}\right)\le C m^{-1/2}.     \tag{2}
\]
In particular a length at least \(n^{1/4}\) has probability \(1-o(1)\) when \(m=n+O(1)\).

For \(J=\lfloor n^{1/4}\rfloor\ge2\) put \(g(\ell)=\min(1,\log\ell/\log J)\), and let \(F=\sigma(Q)g(L)\) with any topology sign \(\sigma\) taking values in \(\{-1,0,1\}\). The topology can change only at \(L=1\), where \(F=0\). For any stationary quartet distribution for which (2) holds (including the averaged case below), reversibility allows us to count only downward \(L\)-moves in the Dirichlet form \(\mathcal E(F,F)=\tfrac12\mathbb E[(F'-F)^2]\). Indeed equal-level moves contribute nothing and reversed level-changing moves contribute identically. By (1)–(2) and the elementary log increment bound,
\[
 \mathcal E(F,F)\le \sum_{\ell=2}^J p_m(\ell)\frac{C\ell}{n}
       \bigg(\frac{\log\ell-\log(\ell-1)}{\log J}\bigg)^2
 \le \frac{C}{n^{3/2}(\log J)^2}\sum_{\ell=2}^J\frac{\ell}{(\ell-1)^2}
 \le \frac{C}{n^{3/2}\log n}.                                     \tag{3}
\]
For the cladogram take \(+1,-1,0\) on the three possible divisions. Uniform leaf-label symmetry makes these equally probable conditional on \(L\). Thus \(\operatorname{Var}F=(2/3)\mathbb E[g(L)^2]\ge c\) for large \(n\). The variational characterization of the ordinary spectral gap proves the cladogram assertion.

## 3. Triangulations: averaging energies and retaining deterministic mark variance

For the polygon, distinguish one side as a root, and choose the quartet uniformly from the other \(n-1\) sides, independently of the triangulation. If all the nonroot sides are assigned independent uniform distinct labels by a random permutation, then after forgetting the plane embedding the completed dual is a uniform unrooted labeled binary tree with its distinguished root label. Indeed rooting at that leaf, every labeled shape has exactly \(2^{n-2}\) plane embeddings, one binary left/right choice at each internal vertex; the labels eliminate any automorphism ambiguity. The randomly marked quartet is equivalently the set of locations of four fixed nonroot labels. Hence its **averaged** length distribution satisfies (2) with \(m=n\), and the **average** of the deterministic-quartet Dirichlet energies satisfies (3). For each deterministic quartet, choose signs \(+1,-1\) on the two noncrossing divisions of its cyclic labels.

We now bound the average of the deterministic-quartet variances, not the variance that could come merely from moving the four marks. Consider quartets whose consecutive cyclic gaps are all at least \(n/8\); even excluding the root side these form a fixed positive fraction of the choices, by choosing one side in each of four small intervals spaced a quarter-turn apart. For either chosen noncrossing division, take two intervals of polygon vertices \(I,J\) of cardinality at least \(cn\), strictly inside the two appropriate opposite gaps between the marks. Every diagonal from \(I\) to \(J\) divides the quartet by the prescribed division. Its two sides each contain a fixed positive fraction of the polygon vertices. Let \(Z\) count the included diagonals of this form in a uniform triangulation. Each included diagonal contributes one to \(L\) and enforces the prescribed division.

The Catalan formula and \(C_r\asymp 4^r/(r+1)^{3/2}\) show that each such diagonal is present with probability \(\asymp n^{-3/2}\), by the product of the two Catalan counts divided by \(C_{n-2}\). Thus \(\mathbb E Z\asymp\sqrt n\). Crossing pairs have probability zero. For any distinct noncrossing pair with endpoint separations \(a\) in \(I\) and \(b\) in \(J\), the two outer polygons each have at least \(cn\) vertices, and the middle polygon has \(a+b+2\) vertices (also when one separation is zero, i.e. a shared endpoint). Their three Catalan indices sum to \(n-2\). The probability of the pair is therefore at most \(C n^{-3/2}(1+a+b)^{-3/2}\). For each first diagonal and each pair of separations there are at most four possible second diagonals. Since \(\sum_{0\le a,b\le n}(1+a+b)^{-3/2}=O(\sqrt n)\), summing pair contributions gives \(\mathbb E Z^2=O(n)\). All constants here are uniform over the well-separated quartets and both divisions.

The second-moment inequality now gives \(\mathbb P(Z\ge c\sqrt n)\ge c'\) separately for each division. As \(J=o(\sqrt n)\), the corresponding deterministic \(F\) equals \(+1\) and \(-1\), each with probability at least \(c'\), so its variance is bounded below by an absolute positive constant. The same holds for the average variance over all the quartets, because a positive fraction are well separated. Apply the Poincaré inequality to each deterministic quartet and average: the average variance is at most \(\tau_{\rm rel}\) times the average Dirichlet energy. Bound (3) then proves the triangulation assertion with the specified one-diagonal-per-step normalization.
