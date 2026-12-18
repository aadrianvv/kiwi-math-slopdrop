# Binary and ternary harmonic measures on the Cantor set are mutually singular

Research draft, 18 December 2026. Proof checked independently internally; not externally refereed. Let \(E\) be the middle-thirds Cantor set. On the maximal \(b\)-adic coding tree \(T_{[b]}(E)\), run simple random walk from the root, and write \(\nu_b\) for the image in \(E\) of its limiting ray. Then **\(\nu_2\perp\nu_3\)**. This answers [Benjamini–Peres (1992), Question 1, printed p. 591](https://www.numdam.org/item/AIHPB_1992__28_4_557_0.pdf#page=36), repeated as [Lyons–Peres, Probability on Trees and Networks (2016), Question 16.7](https://rdlyons.pages.iu.edu/prbtree/book_pb.pdf#page=559) (printed p. 542 in the linked author version). [Mozolyako's 2025 Sirius lecture notes, §4](https://www.mathnet.ru/ConfLogos/2557/Program_014s.pdf#page=19) restate it as an open problem; targeted searches for the exact named question and the binary/ternary harmonic-measure comparison found no intervening resolution. Benjamini–Peres's Example 6 proved singularity between coding bases on a different compact set. This is not a statement about the Euclidean harmonic measure of a domain.

### 1. Tree flows and one dyadic split

Write \(\mu=\nu_3\), the balanced Cantor probability, and \(s=\log 2/\log 3\). In the ternary tree the two basic-set children have identical transient subtrees; any extra ray of a ternary endpoint is a zero-conductance chain. This yields the product law of the two digits. For every real interval \(I\), \(\mu(I)\le4|I|^s\): if \(3^{-j-1}<|I|\le3^{-j}\), it meets at most two level-\(j\) basic intervals of mass \(2^{-j}\) each. The normalized restriction to a ternary basic interval of length \(u\) has the same bound \(4(|I|/u)^s\) by similarity.

Work on the boundary of the maximal binary coding tree, whose nodes are closed dyadic intervals intersecting \(E\). A ray maps to its unique intersection point; non-dyadic points have a unique ray. Lift \(\mu\) to that boundary and denote the walk's ray law there by \(\lambda\). A boundary probability on a subtree induces a unit flow by taking masses of its cylinders on edges; the energy in each layer is at most the largest cylinder mass. Thus the lifted Cantor probability has finite energy \(\sum_{j\ge1}4\,2^{-sj}\), proving transience. The conditional harmonic mass of a child of a vertex \(P\) of positive harmonic mass is its branch conductance divided by the sum at the children (all conductances measured from \(P\), including that child's initial edge). For example, the probability that the limiting ray traverses \(P\to P'\) equals the expected number of visits to \(P\) times \(1/\deg(P)\) times the probability from \(P'\) of avoiding \(P\) forever: this counts the unique departure that never returns. The latter avoidance probability is precisely the conductance through that unit series edge, by the electrical hitting-probability identity. Missing or recurrent branches have conductance zero.

A dyadic parent \(P=[c-l,c+l]\) with midpoint \(c\) is called good if some ternary basic interval \(J=[a,a+L]\) satisfies all the following:
\[
3l<L<5l,\qquad (a-L,a)\cap E=\varnothing,\qquad \varepsilon l/2<c-a<\varepsilon l ,
\tag{1}
\]
where \(0<\varepsilon<1/4\) will be fixed. Put \(h=c-a\), and let \(P_-\) be its left child. The predecessor gap excludes any other Cantor component from the left edge \(c-l\) up to \(a\), while \(c+l<a+L\). The whole Cantor mass of \(P\) is therefore in the copy \(E\cap J\); that of \(P_-\) lies in \([a,a+h]\). The leftmost subcopy of \(J\) with length \(u\in(l/3,l]\) lies in \(P\) and has mass \(u^s\). In particular the left conditional Cantor mass is bounded by \(q=\mu(P_-)/\mu(P)\le 8\varepsilon^s\).

For the left conductance use instead the leftmost subcopy of \(J\) of length \(v\in(h/3,h]\), contained in \(P_-\). Its normalized Cantor probability induces a unit flow through the initial edge \(P\to P_-\) and then down that child. At relative depth \(j\ge1\) in \(P_-\), the largest flow is at most \(\min(1,4(l2^{-j}/v)^s)\). Thus its energy is at most \(1+\lceil\log_2(l/v)\rceil+C_s\), where one can take \(C_s=4/(1-2^{-s})\). By Thomson's principle the left conductance is at least the reciprocal of this bound; each of the two branch conductances is at most \(1\) by its initial edge. Consequently the left conditional harmonic mass is at least
\[
p_0=\frac{1}{2[1+\lceil\log_2(6/\varepsilon)\rceil+C_s]}.
\tag{2}
\]
Fix \(\varepsilon>0\) sufficiently small that \(8\varepsilon^s\le p_0/4\). Every good vertex of positive harmonic mass now has its two child laws separated by a uniform Hellinger gap.

### 2. These actual dyadic vertices recur on Cantor-almost every ray

For a ternary word of length \(m\), write its basic interval's left endpoint as \(a=2\sum_{i=1}^m B_i3^{-i}\), where the \(B_i\) are fair independent bits under \(\mu\). If \(B_m=1\), its interval has immediate predecessor gap of length \(3^{-m}\). For a dyadic child length \(l=2^{-n}\), put \(r=2^{n-1}3^{-m}=L/(2l)\). We seek actual dyadic midpoint positions, namely
\[
\{2^{n-1}a\}\in U=(1/2-\varepsilon/2,\ 1/2-\varepsilon/4).
\tag{3}
\]
This means that the midpoint \(c\) of the depth \(n-1\) dyadic interval containing \(a\) satisfies (1), provided \(3/2<r<5/2\).

Choose an integer \(Q\) coprime to \(3\) with \(1/Q<\varepsilon/16\), let \(e\) be the order of \(3\) modulo \(Q\), and set \(K=(Q-1)e+1\). In the last \(K\) ternary bits fix the units bit \(B_m=1\), and all other bits to zero except positions \(j=m-i=e,2e,\ldots,(Q-1)e\) counted from the units bit. For each \(k=0,\ldots,Q-1\), allow the word in which exactly the first \(k\) of those positions are one. Relative to the \(k=0\) word, the shift in \(2^{n-1}a\) is \(2r\sum_{j=e,2e,\ldots,ke}3^j\). At \(r_*=2+1/(2Q)\), these shifts are \(k/Q\) modulo \(1\), because \(3^j\equiv1\bmod Q\). Choose a fixed open interval \(V\subset(3/2,5/2)\) about \(r_*\) so small that every shift differs from its value at \(r_*\) by less than \(\varepsilon/32\). Whichever absolute phase the earlier \(m-K\) bits and the fixed units bit supply at the actual \(r\in V\), the \(Q\) equally spaced phases have one in the middle half of \(U\); the perturbation keeps it in \(U\). Thus at least one admissible suffix, for every past prefix, meets (3) exactly in the fixed dyadic grid.

The irrationality of \(\log_2 3\) gives infinitely many pairs \((m,n)\) with \(2^{n-1}3^{-m}\in V\); choose such a deterministic sequence with \(m\)'s separated by more than \(K+3\) and \(n\)'s strictly increasing. At such a pair, also require the next three ternary bits to be zero. Then the point lies in \([a,a+L/27]\subset P\) since \(L<5l\); its actual dyadic ray therefore visits the good parent at depth \(n-1\), except for dyadic endpoints, a \(\mu\)-null set. Conditional on the first \(m-K\) ternary bits, the combined suffix and three zeros have probability at least \(2^{-K-3}\), uniformly in the past. All previous trials are measurable in this past, so iterated conditional expectations bound the chance of any \(N\) consecutive failures by \((1-2^{-K-3})^N\). This establishes almost-sure infinitely many visits to good vertices. The guarantee was proved in the independent ternary filtration, but its conclusion concerns the actual nested dyadic partition of the sampled point, not a translated grid or independently resampled offsets. The good-vertex indicator is a function of its current dyadic cylinder, as the next step requires.

### 3. Infinitely many biased splits give singularity

For a sampled ray \(x\) under \(\mu\), write \(C_j(x)\) for its level-\(j\) dyadic cylinder and \(Y_j=(\lambda(C_j(x))/\mu(C_j(x)))^{1/2}\). The denominator is positive almost surely for all \(j\). Given the ray through level \(j\), when \(Y_j>0\) one has
\[
\mathbb E_\mu[Y_{j+1}\mid C_j]=Y_j\sum_{\text{children }i}\sqrt{p_i q_i},
\]
where \(p_i,q_i\) are the conditional harmonic and Cantor masses (zero Cantor children contribute zero). When \(Y_j=0\), all descendants also have zero harmonic mass. The affinity is at most \(1\) on every cylinder. On a good cylinder with \(Y_j>0\), (2) and \(q\le p_0/4\) give
\[
1-\sum_i\sqrt{p_iq_i}=\tfrac12\sum_i(\sqrt{p_i}-\sqrt{q_i})^2\ \ge\ p_0/8.
\]
Telescoping expectations yields \(\mathbb E_\mu\sum_{j\ge0}Y_j\,\mathbf 1_{\{C_j\ {\rm good}\}}\le 8/p_0\). The nonnegative supermartingale \(Y_j\) converges almost surely. By §2 its limit must be zero, since a positive limit along infinitely many good indices would give an infinite sum.

For completeness, for any \(\delta>0\) the set where \(\mu(C_j)>0\) and \(\lambda(C_j)/\mu(C_j)\le\delta\) has \(\lambda\)-mass at most \(\delta\) by summing over cylinders at that level. The set where these two inequalities hold for all sufficiently large \(j\) also has mass at most \(\delta\), and it has full \(\mu\)-measure by the preceding limit. Intersect such sets for \(\delta\downarrow0\); this gives a Borel set of full \(\mu\)-mass and zero \(\lambda\)-mass. Remove the preimages of the countable dyadic endpoints, preserving that conclusion; the coding map is then a Borel bijection to the non-dyadic points of \(E\), so the image is Borel, and no alternate ray can charge it. This proves the asserted mutual singularity on \(E\).
