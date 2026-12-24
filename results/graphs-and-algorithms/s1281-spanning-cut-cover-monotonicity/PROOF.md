# Strict decrease of the even spanning-cut cover constants

18 December 2026. Proof independently checked; exact priority remains provisional. This concerns **total edge multiplicity** in covers by spanning cuts, not the minimum number of blocks in the ordinary hypergraph Graham–Pollak problem.

For \(n\ge r\ge2\), an \(r\)-cut of \(K_n^{(r)}\) is the complete \(r\)-partite \(r\)-graph whose \(r\) nonempty parts partition *all* \(n\) vertices. Write \(t_r(n)\) for the least total size \(\sum_C |E(C)|\) of a family of \(r\)-cuts covering \(K_n^{(r)}\), \(c_r(n)=t_r(n)/\binom nr\), and \(c_r=\lim_{n\to\infty}c_r(n)\). These are the parameters of [Cioabă–Kündgen–Timmons–Vysotsky, CPC 20 (2011), 519–527](https://doi.org/10.1017/S096354831100006X). In [§5, directly after Theorem 10, printed p. 526](https://bpb-us-w2.wpmucdn.com/sites.udel.edu/dist/d/5653/files/2017/02/11CPCPrint-1n9ob9p.pdf#page=8), they distinguish their decreasing explicit construction bound from the unproved decrease of the optimal constants \(c_{2k}\).

**Theorem.** For \(R=r+2\), \(r\ge2\) and \(n\ge R\), partition \([n]\) into \(R\) groups with sizes \(n_1,\ldots,n_R\) differing by at most one, and set \(\theta_{n,R}=\prod_i n_i/\binom nR\). Then
\[
 c_R(n)-1\le (1-\theta_{n,R})\big(c_{R-2}(n-2)-1\big).
 \tag{1}
\]
In particular, for every even \(r\ge2\),
\[
 \boxed{\quad
  c_{r+2}-1\le
  \left(1-\frac{(r+2)!}{(r+2)^{r+2}}\right)(c_r-1)
  <c_r-1 .
 \quad}
 \tag{2}
\]
Thus the decrease is strict even for the limiting optimal constants, not merely at finite order.

## 1. Uniform edge averaging

Let \(N\ge s\), and give the \(s\)-sets of an \(N\)-element set arbitrary nonnegative weights \(w(I)\). Choose a minimum-total-size unweighted spanning \(s\)-cut cover and apply a uniform permutation of its vertex labels. For each fixed \(s\)-set \(I\), its expected covering multiplicity is exactly \(c_s(N)\), since its inverse image is uniform over all \(s\)-sets. Consequently some permutation gives a spanning cover with weighted total size at most \(c_s(N)\sum_I w(I)\). No assumption on the weights beyond nonnegativity is used. Repeated identical cuts, if any arise, can always be discarded without harming coverage.

Also \(c_s(M)\le c_s(N)\) for \(s\le M\le N\): restrict a minimum cover on \(N\) labels to a uniformly random \(M\)-set, discarding cuts with an empty part after restriction. Each surviving cut is spanning on the smaller set, and on average every original edge contributes in the proportion \(\binom Ms/\binom Ns\). This is the finite order monotonicity from the original paper, not the uniformity monotonicity in (2).

## 2. Partition by the first repeated group

More generally take any \(g\in[R,n]\) nonempty groups \(G_1,\ldots,G_g\) and any fixed linear order within each group. Call an \(R\)-edge *distinct-group* if it uses at most one vertex in each group. Its support of \(R\) group indices is an \(R\)-set of the quotient labels \([g]\). A spanning \(R\)-cut on \([g]\) lifts by putting each group wholly in its label's part; it cuts only distinct-group edges. By §1 with weights \(w(I)=\prod_{i\in I}|G_i|\), the distinct-group stratum can be covered at total size at most \(c_R(g)\) times its size. In particular it costs exactly its size when \(g=R\): use the single cut whose parts are the groups.

Every remaining edge has a unique earliest group \(G_i\) used at least twice, and a unique second vertex \(v\) in its intersection with \(G_i\). Fix such a pair \((i,v)\), and write \(A=\{x\in G_i:x<v\}\). The sector consists precisely of the edges
\[
 \{a,v\}\cup J,\qquad a\in A,\quad
 J\in\binom{V\setminus(A\cup\{v\})}{r},\quad
 |J\cap G_j|\le1\quad(j<i).
\]
Vertices of \(G_i\) later than \(v\) are unrestricted in \(J\). If \(A\) is empty or the displayed sector is empty, there is nothing to do.

On the remainder \(V\setminus(A\cup\{v\})\), contract each whole earlier group \(G_j\), \(j<i\), to one atom of weight \(|G_j|\). All other vertices remain singleton atoms of weight 1. Let \(N\) be the number of atoms; then \(r\le N\le n-2\) for a nonempty sector. Every spanning \(r\)-cut of these atoms lifts to a spanning \(R\)-cut of \(V\): replace each atom by its constituent vertices, and add the two nonempty parts \(A,\{v\}\). Every edge of this lifted cut is in the specified sector: it has exactly one vertex before \(v\) in \(G_i\), contains \(v\), and cannot use two vertices in an earlier group since that group is monochromatic in the cut. Conversely every edge of the sector corresponds to an \(r\)-set of distinct atoms, and is covered whenever that atom set is cut. For a fixed atom \(r\)-set \(I\), the number of its sector lifts is \(|A|\prod_{u\in I}w_u\).

Apply §1 with these lift counts as weights. A choice of spanning atom cuts covers the sector with total size at most \(c_r(N)\) times its size, hence at most \(c_r(n-2)\) times its size. Distinct sectors and the distinct-group stratum are disjoint, so their sizes and costs can be summed. We obtain, more generally,
\[
 c_R(n)\le
     \theta\,c_R(g)+(1-\theta)c_{R-2}(n-2),\qquad
 \theta=\frac{\sum_{I\in\binom{[g]}R}\prod_{i\in I}|G_i|}{\binom nR}.
 \tag{3}
\]
Taking \(g=R\) gives (1).

## 3. Limits and the strict step

For even uniformities, \(c_2(n)\le2\) by the star cuts; (1) inductively gives \(c_r(n)\le2\) for all even \(r\). Together with §1's monotonicity in \(n\), this proves the existence of the finite limits used in (2). In odd uniformities the familiar ordered partitions give \(c_r(n)=1\), also by induction from the \(r=3\) median cut (and (1)). If \(r\) is even, restriction to \(r+1\) labels gives a lower bound \(c_r(n)\ge(r+2)/(r+1)>1\) for \(n\ge r+1\): every nonempty spanning \(r\)-cut there has one doubleton part and \(r-1\) singleton parts, hence has exactly two edges, whereas the complete \(r\)-graph has \(r+1\) edges, an odd number. The total size of any cover is therefore at least \(r+2\). Finally the balanced groups give \(\theta_{n,R}\to R!/R^R\); letting \(n\to\infty\) in (1) proves (2). The finite inequality is likewise strict against \(c_{R-2}(n-2)\) for even \(R\ge4\) and \(n\ge R+1\).

**Priority and scope.** The 2011 published article explicitly leaves the decrease of \(c_{2k}\) unproved in §5, not the monotonicity in \(n\). The article's companion result using bipartitions and all edges that meet both sides is a different statistic. So is the ordinary hypergraph Graham–Pollak number (minimum count of possibly nonspanning blocks in an exact partition). In particular nothing here proves \(c_5<1\) in that other notation. Targeted primary-source searches and direct code search in the solved-conjectures comparison repository did not locate this spanning-cut monotonicity theorem; this is a scope and priority screen, not a certification of novelty.
