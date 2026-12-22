# Partite free-coordinate minors in almost every matroid

Research draft, 18 December 2026. Independently checked in draft; external novelty review pending.

**Theorem.** Let \(H\) be a fixed rank-\(h\) sparse paving matroid with \(h\ge3\), whose circuit-hyperplane \(h\)-graph is \(h\)-partite. Suppose every circuit-hyperplane has a private marked element (an element on no other circuit-hyperplane); remove one such mark per edge to obtain a simple \((h-1)\)-uniform core \(F\) on the remaining \(b\) vertices. Suppose every selection of distinct \(E_1,\ldots,E_a\in F\), \(1\le a\le h\), and \(U\subset V(F)\) with \(|U|=h-a\) has a vertex in exactly one \(E_i\) and outside \(U\), except when \(a=1,U=E_1\). Then almost every **labeled matroid** on \([n]\), not just sparse paving matroids, contains \(H\) as a minor.

In particular this holds for the rank-three target whose circuit-hyperplanes are the one-private-vertex edge expansions of any fixed triangle-free three-colorable simple graph (e.g. arbitrary complete bipartite graphs, not only matching or star cores). This is a direct partial result on [Mayhew–Newman–Welsh–Whittle 2011 Conjecture 1.7, p. 884](https://homepages.ecs.vuw.ac.nz/~whittle/pubs/on-the-asymptotic-proportion-of-connected-matroids.pdf#page=4). It uses no assertion that almost all matroids are sparse paving. The same result holds for duals of these targets, by uniform duality. For triangle cores the free-coordinate condition fails; this does not claim \(W^3\) or \(M(K_4)\) individually in general matroids, or any arbitrary target. The broader, potentially non-free-coordinate family with **sparse paving** sources remains in [the companion](sparse-paving-partite-private-minors.md).

## 1. Typical actual circuit-hyperplanes versus other nonbases

Write \(W(M)\) for the actual circuit-hyperplanes, \(U(M)\) for all remaining rank-sized nonbases. An \(R\)-element circuit-hyperplane of a rank-\(R\) matroid has all its \(R-1\) subsets independent; if two such hyperplanes shared an \(R-1\)-subset they would both be its closure. Thus \(W(M)\) is a Johnson stable set in all matroids, and \(R,U(M),W(M)\) specify the matroid via its bases.

Use [Pendavingh–van der Pol, On the Number of Bases of Almost All Matroids](https://arxiv.org/pdf/1602.04763), Theorems 1.3, 3.4 and 4.5. Here are the exact needed consequences. Almost all matroids lie in a class \(\mathcal N\) such that the number of distinct possible \(U(M)\) at any fixed rank is at most
\[
 2^{O\bigl(\binom{n}{\lfloor n/2\rfloor}\log^3 n/n^2\bigr)}.
\]
Almost all ranks are in \([n/3,2n/3]\), and almost all matroids satisfy \(|U(M)|/\binom{n}{R}=O(\log^3 n/n)\). These consequences hold in the labeled model and do not assume pavingness. The bound on the description count does not bound every \(U(M)\) by its logarithm; the size input is separate.

Put \(N_R=\binom{n}{R}\) and \(N_*=\binom{n}{\lfloor n/2\rfloor}\). The independent-set fingerprint bound in [the companion, §4](sparse-paving-partite-private-minors.md) gives at most \(2^{(1/2+o(1))N_R/n}\) stable \(W\)'s of size \(<\epsilon N_R/n\), for one positive \(\epsilon\), uniformly in the indicated proportional ranks. For completeness, repeatedly select the maximum-degree available Johnson vertex; if selected into \(W\) record it and delete its neighbors, otherwise discard it singly. \(WW^\top=RI+A_J\) for the incidence matrix \(W\) between \(R\)-sets and \((R-1)\)-sets, and complementation bounds \(\lambda_{\min}(A_J)\) below by \(-\min(R,n-R)\). Until the available set has at most \(4N_R/n\) elements, its average degree is at least \(c n^2\) times its fraction of all vertices. Thus \(O(N_R\log n/n^2)\) records suffice and reconstruct the terminal set. There are \(2^{o(N_R/n)}\) records. The terminal binomial count for at most \(\epsilon N_R/n\) occupied vertices has exponent at most \((4H_2(\epsilon/4)+o(1))N_R/n<(1/2+o(1))N_R/n\).

Combining this absolute count with the possible \(U\)'s and summing over the central ranks, the number of small-\(W\) matroids in \(\mathcal N\) is at most \((n+1)2^{(1/2+o(1))N_*/n}\). There are at least \(2^{N_*/n}\) labeled matroids by taking all subfamilies of one largest Graham–Sloane residue class of middle-sized subsets. So for almost every matroid,
\[
 |W(M)|\ge\epsilon N_R/n,\quad |U(M)|\le C N_R\log^3 n/n,\quad n/3\le R\le 2n/3 .
 \tag{1}
\]

## 2. A contraction with both properties, not just two separate contractions

Suppose (1) holds. For a uniformly chosen \((R-h)\)-subset \(A\) of the ground set, set \(v=n-R+h\),
\[
 \mathcal W_A=\{S: |S|=h,\ S\cap A=\varnothing,\ A\cup S\in W(M)\},\qquad
 \mathcal U_A=\{S: |S|=h,\ S\cap A=\varnothing,\ A\cup S\in U(M)\}.
\]
Define these even before knowing whether \(A\) is independent. The mean sizes are \(|W(M)|\binom vh/N_R\) and \(|U(M)|\binom vh/N_R\), respectively, by the same double count. In particular the first mean is at least \(\delta_0v^{h-1}\) for a fixed \(\delta_0>0\) and all \(n\) large. Each \(\mathcal W_A\) is a packing with \((h-1)\)-face degree at most one, hence of size at most \(\binom v{h-1}/h\). Consequently a proportion bounded below by a positive constant of the \(A\)'s have \(|\mathcal W_A|\ge(\delta_0/2)v^{h-1}\). Meanwhile Markov bounds the proportion with \(|\mathcal U_A|>\sqrt{\log^3 n/n}\,v^h\) by \(O(\sqrt{\log^3 n/n})=o(1)\). Choose one \(A\) satisfying both good bounds. It is independent since it is a proper subset of an actual circuit-hyperplane supplied by \(\mathcal W_A\). The contraction \(M/A\) has rank \(h\) and its complete collection of \(h\)-nonbases is exactly \(\mathcal W_A\cup\mathcal U_A\); no extra rank or purity assumption is required.

## 3. All unwanted label-tuples have bounded fibres

The dense-shadow theorem of [the companion, §2](sparse-paving-partite-private-minors.md) applies to \(\mathcal W_A\). It yields \(\Omega_{H,\delta_0}(v^b)\) core embeddings into its \((h-1)\)-shadow, with every marked element installed at the unique completion of its core edge. Recall the reason for density: the packing supplies edge-disjoint \(K_h^{(h-1)}\)'s, hypergraph removal gives a positive density of such cliques, and repeated Jensen gives a positive density of any fixed blow-up. Face uniqueness makes all noninjective completions cost \(O(v^{b-1})\) (fix all but one core variable). Retain only injective full embeddings. In the next count labels prescribed as outputs are always distinct.

Fix any unwanted \(h\)-set of target labels. Let it consist of \(a\) marks on distinct core edges \(E_1,\ldots,E_a\) and \(h-a\) explicit core labels in \(U\). If \(a=0\), specifying its ordered image pins \(h\) distinct core variables, so gives at most \(v^{b-h}\) preimages. Suppose \(a\ge1\). We build a deletion order of these \(a\) core edges and choose one vertex per deleted edge. At each step choose a vertex in the removed edge outside \(U\) and all still remaining edges. To apply the stated criterion with \(a'\) remaining edges, pad \(U\) to size \(h-a'\). With \(a'\ge2\) there is no exception. With \(a'=1\), we can choose the padding to differ from the last edge: if initially \(a=1\) this is the definition of unwanted, and if initially \(a\ge2\) then \(|U|\le h-2\) and the core has at least \(h\) vertices (two distinct \((h-1)\)-edges). Pad using a vertex outside the last edge when necessary. No picked vertex occurs in a later edge, so all \(a\) picks are distinct and outside the \(h-a\) pinned variables. The argument also proves \(b\ge h\) whenever such an unwanted \(h\)-set exists.

Prescribe the ordered tuple of all \(h\) outputs of this unwanted label set. Among the core inputs, the \(h-a\) explicit images are pinned. Choose the values of the remaining \(b-h\) variables other than the \(a\) picked vertices in at most \(v^{b-h}\) ways. Solve for the picked vertices in reverse edge-deletion order. At each step every other core input in that edge is known (earlier picks never belong to later edges, and later picks have already been solved); its marked output is also prescribed. Therefore the known \(h-2\) core images plus that marked image form an \((h-1)\)-face, whose completion in \(\mathcal W_A\) forces the missing input uniquely or is impossible. So the unwanted image tuple has at most \(v^{b-h}\) preimages, as claimed.

For this unwanted target \(h\)-set, the number of embeddings carrying it into \(\mathcal W_A\cup\mathcal U_A\) is now at most
\[
 h!\,(|\mathcal W_A|+|\mathcal U_A|)\,v^{b-h}=o(v^b).
\]
This is why mere order-\(v^{b-1}\) collision counting is not enough to discard the non-circuit-hyperplanes, whereas reversing the entire deletion order is. Sum over the finitely many unwanted sets. The remaining \(\Omega(v^b)\) good embeddings have exactly the desired \(h\)-nonbases on the selected vertices; the restriction has rank \(h\) since \(H\) has at least one basis. It is exactly \(H\).

In rank three the pin criterion holds for triangle-free simple cores: one edge has a free endpoint unless its endpoints are precisely the two explicitly named vertices; two different edges have at least two vertices of degree one, so one avoids the single explicit core vertex; three edges without a degree-one vertex would form a triangle. For higher rank the linear high-girth sufficient condition in the companion remains available. Thus (1) supplies the claimed genuine unrestricted-source result.

## Priority

[Critchlow 2016, arXiv:1605.02414](https://arxiv.org/pdf/1605.02414) treats the differently restricted source of sparse paving matroids; §5.2's private-element theorem uses fixed source rank. [Van der Pol 2023, §§1 and 5](https://ris.utwente.nl/ws/portalfiles/portal/354555126/11946-PDF_file-47084-1-10-20231108.pdf) proves wheel or whirl, and lists the already solved fixed uniform targets and three nonuniform rank-three targets on six elements from Pendavingh–van der Pol. None gives the large complete-bipartite-core expansions above. Our proof explicitly uses their 2018 proxy theorem for the nonbasis data and standard hypergraph removal, not a new matroid enumeration result. No exact all-matroid overlap surfaced in targeted searches including the direct Cinna archive query. This is a partial result on the named conjecture, not a full characterization.
