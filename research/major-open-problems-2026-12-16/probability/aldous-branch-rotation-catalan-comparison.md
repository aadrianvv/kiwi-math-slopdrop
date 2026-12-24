# An \(O(\sqrt n)\)-loss comparison from cladogram branch rotations to polygon flips

[Aldous's 2003 open problem, pp. 1–2](https://www.stat.berkeley.edu/~aldous/206-RWG/RWGpapers/clad-mix.pdf#page=2) asks whether the relaxation times of the branch-rotation walk on labelled non-plane cladograms and the flip walk on polygon triangulations are each \(O(n^{3/2})\); he states the matching lower bounds. For the rooted nearest-neighbour interchange (NNI) version, [Spade–Herbei–Kubatko (2014)](https://doi.org/10.1016/j.spl.2013.09.017) gave \(O(n^4)\); see also [Spade's thesis, §2.3, Lemma 10 and Theorem 2, printed pp. 42–43](https://www.asc.ohio-state.edu/herbei.1/Thesis/DaveSpade_Thesis.pdf#page=61). Their chain holds with probability \(1/2\) and otherwise chooses a uniform edge and a uniform one of its two alternatives, so its weighted graph agrees up to constant factors with Aldous's local branch-rotation chain. The much-studied leaf-removal and uniformly chosen edge reinsertion chain has relaxation \(\Theta(n^2)\) [Schweinsberg (2002)](https://doi.org/10.1002/rsa.1029), and TV mixing \(\Theta(n^2)\) [Féray–Teyssier (2026)](https://arxiv.org/abs/2609.16955), but is a different walk. Likewise [Alev–Frishberg–Sarantis–Tetali (ICALP 2026), Theorem 1](https://drops.dagstuhl.de/storage/00lipics/lipics-vol374-icalp2026/html/LIPIcs.ICALP.2026.12/LIPIcs.ICALP.2026.12.html) treat the \emph{plane} walk; the two-step transpositions on Dyck paths in Chen–Peres (2026) are not its polygon flips.

**Theorem.** Let \(t_{\mathrm{br}}(n)\) be the relaxation time of Aldous's branch-rotation walk on rooted, non-plane, full binary trees with \(n\) distinctly labelled terminal leaves. Let \(t_{\mathrm{pol}}(n+1)\) be the relaxation time of uniform diagonal flips on an \((n+1)\)-gon. Then
\[
 t_{\mathrm{br}}(n) \le C\sqrt n\,t_{\mathrm{pol}}(n+1).
\]
In particular \(t_{\mathrm{br}}(n)=\widetilde O(n^{5/2})\), for the original discrete update convention (bounded lazification changes only constants). This improves the older \(O(n^4)\) upper bound on the same local moves, not the distinct up-down chain. It does not settle either \(n^{3/2}\) question; even a sharp polygon bound would give \(O(n^2)\) by this comparison alone. The transfer uses the entire polygon functional inequality, not a path bound on the diameter.

### 1. The planar lift and the two conditional variances

Adjoin a distinguished root stem leaf of label \(*\) to the top of a rooted binary tree when working with unrooted edge notation. This gives a degree-three tree with \(n+1\) terminal leaves. Its \(n-2\) internal edges each have two alternative NNI splits. An alternative is made by detaching one of the ordinary branches at one endpoint and reattaching it to the neighboring branch at the other endpoint. At least one such choice is available despite the prohibition on detaching the root stem: when the upper side contains the stem, the other three branches give the two moves by swapping the non-stem upper branch with one of the two lower branches. There are at most four choices per alternative, all with probability of order \(1/n\) in Aldous's definition. Conversely every non-holding allowed move changes exactly that internal split. Hence it suffices to compare to the uniform internal-edge, uniform alternative chain, with uniform invariant law.

Sample independently a uniform plane full binary shape \(B\) with \(n\) leaves and a uniform permutation \(\pi\) of the terminal labels. Put the labels in left-to-right order \(\pi\) and erase the child order, obtaining \(U\). Every \(U\) has exactly \(2^{n-1}\) preimages, since distinct leaf labels eliminate automorphisms fixing them. Thus \(U\) is uniform and conditional on \(U\) the orientation bits at its \(n-1\) internal nodes are independent fair bits. For a test function \(f(U)\), set \(F(B,\pi)=f(U)\), \(g(\pi)=\mathbb E_B F(B,\pi)\) and
\[
 V_0=\mathbb E_{\pi}\operatorname{Var}_{B}F(B,\pi),
 \qquad
 \operatorname{Var}(f)=V_0+\operatorname{Var}(g).
\]
At fixed \(\pi\), the uniform plane rotation at an internal edge is the diagonal flip of the rooted dual \((n+1)\)-gon triangulation. Erasing child order maps it to one of the two alternatives at that internal edge of \(U\). Consequently its Dirichlet form averaged over \(\pi\) is at most \(C\mathcal E_{\mathrm{br}}(f)\), by summing the two allowed alternative edge terms instead of the selected one. The planar Poincaré inequality gives
\[
 V_0\le C\,t_{\mathrm{pol}}(n+1)\mathcal E_{\mathrm{br}}(f). \tag{1}
\]
Consider any self-adjoint positive semidefinite Markov kernel \(Q\) acting separately inside each orientation fiber \(U\); its Dirichlet form on \(g(\pi)\) is at most \(\mathbb E\operatorname{Var}(g(\pi)\mid U)\). This latter quantity is at most \(\mathbb E|g(\pi)-F(B,\pi)|^2=V_0\) because \(F\) is a function of \(U\). We construct such a kernel whose induced form on functions of \(\pi\) alone has gap \(c/\sqrt n\). It is important to refresh many pairs \emph{simultaneously} rather than sample one child flip.

### 2. A fiber heat bath with many endpoint swaps

A comb here is an internal vertex with one leaf child \(a\) and another (internal) child whose children are one leaf \(b\) and a middle subtree \(D\). Only combs whose clade has between \(n/16\) and \(15n/16+1\) leaves are considered (and \(n\) may be taken sufficiently large that \(D\) has at least two leaves). Call one eligible in a given embedding if its clade has word \(a\,D\,b\) or \(b\,D\,a\). Flipping both orientation bits at its top and its internal child exchanges only \(a\) and \(b\) in the leaf word, leaves the entire order inside \(D\) unchanged, and preserves eligibility.

Choose a common depth parity uniformly, using depth from the top binary vertex. At every eligible comb of this parity independently toggle its two bits with probability \(1/2\). Combs of the same parity use disjoint pairs of bits. Any nested one must be in the middle subtree of the outer one: its top is not the top or internal-child vertex of the outer one, and cannot lie inside one of its leaf children. Thus the swaps use disjoint leaf pairs. Moreover all eligible or ineligible indicators for this parity are invariant under these toggles. Each such indicator depends only on its own two orientation bits and the unordered clade topology, and these pairs of bits are disjoint. Thus for each fixed parity on each \(U\)-fiber, the kernel uniformly refreshes the group generated by disjoint allowable double flips on every component. It is an orthogonal projection (uniform averaging over each finite orbit); mixing the two parity kernels gives the required positive semidefinite \(Q\).

For a fixed plane shape and chosen parity let \(M\) be the matching of pairs of leaf \emph{positions} so refreshed. All simultaneous changes in \(\pi\) are the products of the independent transpositions of these pairs at their original positions. To see the position claim for a nested comb, toggling its ancestor preserves its middle block in the same interval, since only the two singleton endpoints of the ancestor swap. The matching depends on \(B\) and the parity alone, not on the labels. Hence for functions of \(\pi\), the averaged form of \(Q\) is exactly the right-convolution form of the operator
\[
 P=\mathbb E_M P_M,\qquad P_M=\prod_{\{i,j\}\in M}\tfrac12(I+R_{ij}),
\]
where \(R_{ij}\) acts by the transposition of positions \(i,j\). No assertion that running the kernel projects to a Markov trajectory on orders is needed.

For \(n/16\le j-i\le15n/16\) write \(k=j-i+1\). The event that there is a subtree on positions \(i,\ldots,j\) and that it is of plane form \(a(D b)\) is counted by \(C_{k-3}C_{n-k}\), with \(C_r=(r+1)^{-1}\binom{2r}{r}\). Contract the prescribed subtree to the \(i\)th leaf of the outside tree; there are \(C_{n-k}\) choices there, and \(C_{k-3}\) choices of the middle subtree on \(k-2\) leaves. The total is divided by \(C_{n-1}\). Catalan estimates and the independent depth parity give
\[
 \mathbb P(\{i,j\}\in M)\ge c\,n^{-3/2}
 \quad(n/16\le j-i\le15n/16). \tag{2}
\]
No independence between the positions tested in this lower bound is asserted or used.

### 3. Spectral estimate for the parallel shuffle

Work in a unitary irreducible representation \(V^\lambda\) of \(S_n\), where \(\lambda\vdash n\), \(\lambda\ne(n)\), and let \(s=n-\lambda_1\ge1\). The representation embeds in the permutation representation on ordered \(s\)-tuples of distinct positions: by the ordinary Young branching rule, restriction to \(S_{n-s}\) contains the trivial representation, because one can remove the \(s\) boxes below the first row in corner-removal order. Frobenius reciprocity gives the assertion.

For any matching \(M\) of positions the commuting \(R_{ij}\) are self-adjoint involutions. No simultaneous eigenspace can have more than \(s\) negative signs. Indeed in the ordered-tuple representation any given \(s\)-tuple avoids both endpoints of at least one of any \(s+1\) disjoint pairs. That corresponding transposition fixes the tuple, forcing the value of a vector with all those negative signs to vanish there. Thus, by simultaneous diagonalization,
\[
 I-P_M\succeq (2s)^{-1}\sum_{e\in M}(I-R_e).
\]
Averaging and using (2) gives
\[
 I-P\succeq \frac{c}{s n^{3/2}}\sum_{e\ {\rm long}}(I-R_e). \tag{3}
\]
The long graph (positions whose distance is in \([n/16,15n/16]\)) has degree at least \(3n/4-O(1)\). Hence each pair \(i,j\) has at least \(c n\) common long neighbors. Write \((ij)=(ik)(jk)(ik)\) for such a neighbor \(k\). The three-term square triangle inequality on representation vectors and unitary invariance bound the \(ij\) form by a constant times those of \(ik,jk\). Average over common neighbors and sum over all \(i,j\). Each long pair is charged by \(O(n)\) choices of the other endpoint, each with weight \(O(1/n)\), so
\[
 \sum_{e\ {\rm long}}(I-R_e)\succeq c'\sum_{i<j}(I-R_{ij}).
\]
The complete sum on the right is central and acts on \(V^\lambda\) as \(\binom n2-\sum_{(r,k)\in\lambda}(k-r)\), by the standard transposition class-sum/content identity (equivalently the Jucys–Murphy diagonalization). This is at least \(n s/2\): row \(r\) contributes at most \(\binom{\lambda_r}{2}\), and \(\sum_r\binom{\lambda_r}{2}\le n(\lambda_1-1)/2\). Substituting into (3) yields the uniform lower bound \(c''/\sqrt n\) on each nontrivial representation, hence the same spectral gap on the whole uniform order space.

By the fiber variance bound in §1 this proves \(\operatorname{Var}(g)\le C\sqrt n\, V_0\). Combining with (1) gives the asserted cladogram relaxation comparison. All finite exceptional small sizes can be absorbed in the absolute constant (or omitted as one-state cases).