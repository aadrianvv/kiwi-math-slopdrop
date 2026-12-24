# Bipartite matching polynomials in covers: exact random-cover bound and perfect-matching reduction

Let \(G=(U,V,E)\) be a finite simple bipartite graph, let \(M\) be a positive integer, and let \(\pi:L\to G\) be an \(M\)-sheet cover. Let \(Z_G(\mathbf x)\) be the matching generating polynomial including the empty matching, and \(\widehat Z_L(\mathbf x)\) the matching polynomial with the variable of each lifted edge replaced by that of its base edge.

**Theorem (average at every profile).** If the edge transports of \(L\) are independently uniform permutations of \([M]\), then
\[
 {\mathbb E}_L\widehat Z_L(\mathbf x)\preceq_{\rm coeff} Z_G(\mathbf x)^M.
 \tag{1}
\]
The average and the trivial polynomials are equal exactly when \(M=1\) or \(G\) is a forest.

**Reduction (fixed cover; not a proof of the stronger conjecture).** For every fixed sheet number \(M\), the pointwise-in-the-cover analogue of (1) for all bipartite bases is equivalent to its specialization to perfect matchings on square bipartite bases. The nontrivial direction retains the **exact multiplicity of every base edge**. It does not require an injection between finite matchings or a local equality gadget.

The all-matching fixed-cover statement is the natural coefficientwise bipartite matching variant proposed in the Remark after Conjecture 1, p. 2 of [Watanabe 2011](https://arxiv.org/pdf/1109.2445v3#page=2). The fixed-cover perfect statement is the stronger part of [Vontobel, Conjecture 52](https://arxiv.org/pdf/1107.4196#page=19). The **averaged perfect** bound is known by [Huang–Kashyap–Vontobel, arXiv:2306.02280, Theorem 3, first inequality (8)](https://arxiv.org/pdf/2306.02280#page=3). Their paragraph immediately after Proposition 5 and its footnote explicitly record that the earlier fixed-cover proof attempt [Smarandache–Haenggi, arXiv:1503.02217, Lemma 18–Theorem 21](https://arxiv.org/pdf/1503.02217#page=11) is incomplete. **That attempt is not used here.** For arbitrary matchings the exact 2-sheet case follows from the proof of [Csikvári, arXiv:1406.0766, Lemma 4.2](https://arxiv.org/pdf/1406.0766#page=26), which preserves projections; [Lelarge, arXiv:1507.04739](https://arxiv.org/abs/1507.04739) studies the lower/Bethe side and asymptotic attainment by random lifts. I did not locate (1) or the all-matching/perfect equivalence in targeted searches. Neither the principal independent-set conjecture nor the upper matching conjecture over arbitrary regular graphs is asserted here.

## 1. Common reservoir setup

Fix a nonnegative integer edge profile \(\gamma=(\gamma_e)\), put \(k=\sum_e\gamma_e\), and \(d_w=\sum_{e\ni w}\gamma_e\). Write \(a(L)=[\mathbf x^\gamma]\widehat Z_L\), \(b=[\mathbf x^\gamma]Z_G^M\). If \(d_w>M\) either type of lift has no such matching; \(k=0\) is immediate. For positive integers \(q,r\), take \(q\) labelled disjoint base copies. Add an opposite-side private partner for every original vertex, with one private edge. Add \(r\) extra dummy vertices on each side. Make all the dummy vertices (partners plus extras) completely joined across the bipartition. No other edges are added. This is a simple bipartite graph with the same number of vertices on both sides.

Use a separate indeterminate for every original edge in every copy, and weight 1 on all added edges. In the resulting perfect-matching polynomial of an \(M\)-cover, extract the coefficient of profile \(\gamma\) separately on the original edges of every copy. The coefficientwise perfect-matching comparisons apply after setting the dummy variables to 1, since this just sums coefficient inequalities.

Given a tuple of matching restrictions on the original lifted edges, each unmatched original vertex has to use its private partner. The free partners are precisely those corresponding under their private edge transports to matched original vertices. On either side there are \(qk\) free partners, plus \(Mr\) extras. Completing this tuple to a perfect matching now means exactly a perfect matching on these free dummy vertices.

For the **trivial** augmented cover, sheet \(i\) has \(k_i\) free partners on either side, because it originally contains \(k_i\) selected edges. Thus the number of its reservoir completions is \(\prod_i(r+k_i)!\), with \(\sum_i k_i=qk\). Uniformly over the tuple,
\[
 (r!)^M r^{qk}
 \le \prod_i(r+k_i)!
 \le (r!)^M r^{qk}\exp\!\left(\frac{(qk)^2+qk}{2r}\right);
 \tag{2}
\]
the upper follows from \((r+j)!/r!=r^j\prod_{\ell=1}^j(1+\ell/r)\) and \(\log(1+s)\le s\). There are \(b^q\) such tuples. In what follows set \(r=q^3\).

## 2. The averaged theorem

Choose **all** the augmented lift transports independently and uniformly, including original, private, and reservoir edges. Conditional on the original edge transports and any one tuple of original matching restrictions and also on the private transports, there are \(N=Mr+qk\) available vertices on each dummy side. Every bijection of these two sets is a candidate completion. If this bijection asks for \(j\) different entries of a given \(M\times M\) permutation block (its source and target labels are necessarily distinct), their probability of occurring is \(1/(M)_j\ge M^{-j}\). Distinct reservoir blocks are independent. So each candidate bijection occurs with probability at least \(M^{-N}\), and the conditional expected number of completions is at least \(N!M^{-N}\). No per-sheet balance is needed in this random reservoir.

The expected number of tuples of original restrictions is \((\mathbb E a(L))^q\) by independence across copies. Thus the averaged coefficient of the augmented graph is at least \((\mathbb E a(L))^q N!M^{-N}\), whereas its trivial coefficient is bounded by \(b^q\) times the upper in (2). Their comparison follows from the averaged perfect theorem of Huang–Kashyap–Vontobel. Now
\[
 N!M^{-N}\ge (r!)^M r^{qk}\frac{(Mr)!}{M^{Mr}(r!)^M}
 \ge c_M r^{-(M-1)/2}(r!)^M r^{qk}.
\]
The first inequality uses the \(qk\) extra factorial factors \(Mr+j\ge Mr\), and the second is Stirling's formula (also valid for \(M=1\)). After cancellation, the remaining upper loss is polynomial in \(q\) times \(\exp(O(k^2/q))\). Taking \(q\)-th roots and \(q\to\infty\) proves \(\mathbb E a(L)\le b\). If \(b=0\) the same exact comparison gives \(\mathbb E a(L)=0\). No fixed-cover conclusion follows from this averaging argument.

For reference the random-lift coefficient itself is elementary:
\[
 {\mathbb E}a(L)=
 \frac{\prod_{w\in U\cup V}(M)_{d_w}}
 {\prod_{e\in E}\gamma_e!\,(M)_{\gamma_e}}. \tag{3}
\]
Indeed allocate disjoint subsets of the fibre at each vertex to its incident edges in \((M)_{d_w}/\prod_{e\ni w}\gamma_e!\) ways. In block \(e\), the chosen left subset maps to the prescribed right subset with probability \(1/\binom M{\gamma_e}\). Multiplying proves (3); as above the coefficient is zero if \(d_w>M\). Thus (1) gives an explicit edge-profile lower bound on the number of decompositions into ordered ordinary matchings.

## 3. From the fixed perfect conjecture to the fixed all-matching conjecture

Assume the fixed-cover coefficientwise perfect comparison at the given \(M\) on every square base. Fix the original \(M\)-cover \(L\) instead of averaging it. In the \(q\) copies independently relabel every original fibre uniformly before joining the private edges; lift the private and reservoir edges by the identity. Each outcome is a valid cover, to which the assumed comparison applies. The number of original restrictions remains \(a(L)^q\) in every outcome, after the natural bijective identification by the labels.

For any fixed tuple of original restrictions, at each base vertex \(w\) its matched labels in the \(q\) copies after relabeling are iid uniform \(d_w\)-subsets of \([M]\); relabelings at distinct vertices are independent even when the matching endpoints are not. Set \(b_w=\binom M{d_w}\) and let \(q\) tend to infinity through multiples of \(M\) and every \(b_w\). At any vertex the event that all \(b_w\) possible subsets appear exactly \(q/b_w\) times has probability at least \((q+1)^{-b_w}\): the balanced multinomial type maximizes the multinomial coefficient, and there are at most \((q+1)^{b_w}\) types. Simultaneously over all vertices the event therefore costs at most a polynomial:
\[
 \Pr(\text{all these balances})\ge (q+1)^{-\sum_w b_w}.
\]
On this event each label occurs at vertex \(w\) exactly \(qd_w/M\) times. Since the sums of \(d_w\) on the two sides are \(k\), each sheet has \(qk/M\) free partners of each kind. The identity reservoir now yields a number of completions at least the lower in (2). Balancing is over the whole reservoir, not separately per original copy.

By linearity of expectation, then by the assumed fixed-cover perfect comparison for every gauge choice, we obtain
\[
 a(L)^q(q+1)^{-\sum_w b_w}(r!)^M r^{qk}
 \ \le\ b^q(r!)^M r^{qk}
       \exp\!\left(\frac{(qk)^2+qk}{2r}\right).
\]
Cancel and take \(q\)-th roots to deduce \(a(L)\le b\) exactly. Conversely the all-matching comparison implies the perfect comparison by keeping only profiles with \(d_w=M\) at all base vertices. This proves the stated equivalence, without treating Vontobel's fixed-cover conjecture as resolved.

## 4. Exact cycle coefficient and scope

In a base forest every cover is trivial up to fibre relabeling. For any even cycle of length \(\ell\), use the edge profile of one lifted edge per cycle edge and zero elsewhere. Gauge the cycle so only its final edge has holonomy \(\sigma\). Counting the choices of cycle-edge labels with unequal labels at consecutive incident edges gives
\[
 \operatorname{tr}((J-I)^\ell P_\sigma)=(M-1)^\ell+\operatorname{fix}(\sigma)-1,
\]
where \(J\) is the all-ones matrix and \(P_\sigma\) the permutation matrix. The all-ones line has eigenvalue \(M-1\); the orthogonal complement has eigenvalue \(-1\), which disappears under the even power. The trivial coefficient is obtained by replacing \(\operatorname{fix}(\sigma)\) by \(M\). In a uniform lift the holonomy of a simple cycle is uniform and has expected fixed-label count 1. Thus for \(M>1\) a single cycle supplies an averaged strict coefficient gap \(M-1\) as claimed. For any fixed nonflat cover some simple cycle has nonidentity holonomy (tree gauge in each connected component), giving strict at a coefficient even without the fixed-cover ordering theorem.

The reduction's deterministic assertions also apply to loopless bipartite multigraphs: replace each individual parallel edge with a private length-three path, use identity on the first and middle transports, and the edge's original transport on the last. To encode projected multiplicity \(g\), prescribe \(g\) on both outer edges and \(M-g\) on the middle edge. Both new interior fibres are saturated, so each sheet not using the middle edge uses both outer edges. This is a bijection in either lift. For (1) on multigraphs, one can instead perform the same replacement with **independently uniform lifts on all three edges**, so that the effective transport (the product of the three transports along the path) is uniform independently for each original edge; the same saturation argument using transported sheet labels is a bijection.
