# Unbounded mean fragments in a decomposable bridge-addable class

**Theorem.** For every function \(h:\mathbb N\to(0,\infty)\) with \(h(n)\to\infty\), there is one isomorphism-closed, decomposable, bridge-addable (indeed bridge-alterable) class \(\mathcal A\), having a graph of every order, and a sequence \(n_j\to\infty\), such that for a uniform **isomorphism type** \(\widetilde R_n\) in the \(n\)-vertex part of \(\mathcal A\),
\[
 \mathbb E[\operatorname{frag}(\widetilde R_{n_j})]\ge \frac{n_j}{h(n_j)},
 \qquad
 \limsup_n \mathbb E[\operatorname{frag}(\widetilde R_n)]=\infty .
\tag{1}
\]
Here \(\operatorname{frag}\) is the order minus the size of the largest connected component. This refutes **Conjectures 3 and 4** of McDiarmid, [*Connectivity for an unlabelled bridge-addable graph class*, v2 (2020), p. 3](https://arxiv.org/pdf/2001.05256#page=3), individually. Conjecture 3 allows the bound to depend on the class but asks for it at every order, and Conjecture 4 asks for a universal limsup bound; a single class here has unbounded limsup. The 2014 [Oberwolfach report, pp. 708–709](https://publications.mfo.de/bitstream/handle/mfo/3402/OWR_2014_12.pdf?isAllowed=y&sequence=1#page=74) gave the original universal all-order formulation. McDiarmid's own example, in the 2020 note immediately before Conjecture 3, has two equal cycles of variable prescribed size and gives one bad order per class; it does not yield this failure in one class. The paper requires decomposability and bridge-addability, not heredity or bounded degree. We do not settle its connectivity Conjectures 1 and 2, and do not claim a counterexample for hereditary classes. Targeted searches for the two exact 2020 conjectures and for later single-class fragment counterexamples did not find the following construction.

## 1. Many bridgeless block types with few vertex orbits

Fix an integer \(r\ge2\) and a prime \(p>\max(r,2)\); put \(k=rp\). Use \(r\) disjoint named \(p\)-cliques, with vertices in each indexed by \(\mathbb Z_p\). For each pair of parts \(i<j\) choose a set \(S_{ij}\subseteq\mathbb Z_p\) containing zero, and join \(x\) in part \(i\) to \(y\) in part \(j\) if \(y-x\in S_{ij}\). All \(2^{(p-1)\binom r2}\) distinct choices give different graphs on this labeled vertex set. Each graph is connected, because each pair of parts has the matching for offset zero. Each edge in a part lies in a triangle, and each between parts lies in a 4-cycle using another edge of the same matching and the two clique edges. Thus none has a bridge. Simultaneous translation \(x\mapsto x+1\) on every part generates a group \(P\) of order \(p\) having exactly \(r\) vertex orbits. The full automorphism group can only have fewer.

We need a lower bound on **isomorphism types**, not on the number of these labeled graphs. Fix one graph \(X\) from a type with automorphism group \(K\le S_k\). A relabeling \(\sigma X\) is \(P\)-invariant only if \(\sigma^{-1}P\sigma\le K\). Every subgroup of order \(p\) of \(K\) is conjugate in \(K\) to one in a fixed Sylow \(p\)-subgroup of \(K\). Since \(k=rp<p^2\), the \(p\)-part of \(k!\) is \(p^r\); the number of subgroups of order \(p\) in this Sylow subgroup is at most \(p^r\). For each conjugacy class of those subgroups which are conjugate to \(P\) in \(S_k\), fix a representative \(Q\) and a transporter \(\sigma_Q\) with \(\sigma_Q Q \sigma_Q^{-1}=P\). If \(\sigma^{-1}P\sigma=hQh^{-1}\) for \(h\in K\), then \(\sigma h\) is in \(N_{S_k}(P)\sigma_Q\), and \(\sigma h X=\sigma X\). Therefore the number of \(P\)-invariant labeled graphs in a single type is at most \(p^r|N_{S_k}(P)|\).

The normalizer permutes the \(r\) orbits, and conjugation sends the translation generator to its power by one common nonzero residue \(a\); on each orbit one can choose its own translate \(b\) in the map \(x\mapsto ax+b\). Conversely all such maps normalize \(P\). Its order is exactly \(r!(p-1)p^r\). We obtain a set \(\mathscr B(r,p)\) of distinct connected bridgeless types, each with at most \(r\) vertex orbits, with cardinality \(B(r,p)\) satisfying
\[
 B(r,p)\ \ge\ \frac{2^{(p-1)\binom r2}}{r!(p-1)p^{2r}},
 \qquad
 \liminf_{p\to\infty}\frac{\log_2 B(r,p)}{rp}\ge\frac{r-1}{2}
 \quad(r\ \text{fixed}).
\tag{2}
\]
Thus the exponential rate per vertex can be made arbitrarily large, while the number of vertex orbits is fixed before \(p\) is chosen.

## 2. A finite list of old block types has exponential descriptor bounds

For a finite set \(\mathscr D\) of connected bridgeless graph types, fix one labeled representative of each type, including its labeled vertices for attaching edges. Consider all graphs whose induced pieces after deleting every bridge are allowed to have any type in \(\mathscr D\). Collapsing those pieces in any connected graph gives a tree: every edge between pieces is a bridge, so a cycle or parallel edges in their contracted graph would contradict that bridge property. Conversely connecting disjoint allowed pieces along any forest produces a graph of the stated kind.

A rooted component has a descriptor: choose the allowed block containing the root, a vertex representing its root (the incoming vertex at a noninitial node), and at each vertex of that block an ordered list of rooted child descriptors. Decode by attaching the incoming vertex of each child to the vertex of its parent whose list contains it. Every rooted graph of this class has such a descriptor by orienting the block tree from its root block; a descriptor need not be unique. For \(z>0\), weight a descriptor by \(z\) to the power of its total number of vertices. If \(T(z)\) is their total weight, the height-truncated successive sums starting at zero obey the recursion
\[
 T_{\ell+1}(z)=\sum_{D\in\mathscr D}|D|\,z^{|D|}(1-T_\ell(z))^{-|D|}.
\]
Choose \(0<z_*<1/2\) so small that \(\sum_D |D|(2z_*)^{|D|}\le1/2\), possible because the list is finite. Induction and monotone convergence give \(T(z_*)\le1/2\), so an ordered list of old components has weight at most \(2\). Consequently all-old unlabelled graphs at order \(2k\) number at most \(2z_*^{-2k}\).

Suppose now that \(B\) new block types have order \(k\) and exactly one new block is used. Root its connected component at that unique block. Its descriptor consists of the new type with its fixed representative, an ordered list of rooted old components at each one of its \(k\) vertices, and an additional ordered list of unattached old components. This gives total weight at \(z_*\) at most \(B z_*^k(1-T(z_*))^{-k-1}\), again a surjective description of the graph types. The number of graphs of order \(2k\) using exactly one new block is therefore at most \(2 B (2/z_*)^k\).

## 3. Recursive scales and the fragment lower bound

Start with \(\mathscr D_0=\{K_1\}\). Given the finite list \(\mathscr D_{j-1}\), obtain \(z_*\) from §2 and choose a fixed integer \(r_j\ge2\) with \((r_j-1)/2>\log_2(4/z_*)\). Choose a prime \(p_j>\max(r_j,2)\) so large that, for \(k_j=r_jp_j\), all the following hold:
\[
 k_j>2k_{j-1},\qquad
 B_j:=B(r_j,p_j)\ge (4/z_*)^{k_j},\qquad
 k_j/(r_j^2+2)\ge j,\qquad h(2k_j)\ge 2(r_j^2+2).
\]
Ignore the first requirement at \(j=1\). This choice is possible by (2), the infinitude of primes, and \(h(n)\to\infty\). Adjoin \(\mathscr B(r_j,p_j)\) to the old list to get \(\mathscr D_j\). Define one class \(\mathcal A\) by requiring that all pieces after deleting every bridge have type in \(\bigcup_j\mathscr D_j\). The definition is componentwise, so it is decomposable. Adding a bridge between connected components does not change the bridge-deleted pieces; deleting a bridge also preserves all the pieces. Hence the class is bridge-alterable, and it has graphs of every order since \(K_1\) is allowed.

At order \(2k_j\), later blocks are too large. By §2 and the bound on \(B_j\), the total count for zero or one new block is at most \(2 B_j^2(16^{-k_j}+2^{-k_j})\). Let \(D_j=B_j(B_j+1)/2\) be the number of unordered pairs of new types, with repetition. All \(D_j\) disjoint unions are distinct graphs and have \(\operatorname{frag}=k_j\). Each pair can be joined by just one bridge, with at most \(r_j^2\) isomorphism types because each block has at most \(r_j\) vertex orbits; swapping repeated blocks can only reduce the count. These exhaust graphs of order \(2k_j\) with two new blocks. Thus the total count is at most \((1+r_j^2+o(1))D_j\). It follows for all sufficiently large \(j\) that
\[
 \mathbb E[\operatorname{frag}(\widetilde R_{2k_j})]\ \ge\ \frac{k_j}{r_j^2+2}\ \ge\ \max\{j,\ 2k_j/h(2k_j)\}.
\]
This proves (1) with \(n_j=2k_j\) after discarding finitely many indices. The count used only uniform isomorphism types, not a transfer from a labeled model.