# Two primary-fibre repetition criteria for planar lattice tilings

Research draft, 18 December 2026. Proof checked independently internally; not externally refereed.

A nontrivial finite coset partition of \(\mathbb Z^2\) has the **repetition property** if two tiles have the same underlying sublattice. The following are separate sufficient conditions.

1. **One visible primary subgroup, with arbitrary exponents.** Suppose the common scalar period divides \(p^a q^b\), with distinct primes \(p,q\) and \(a,b\ge1\). If some nontrivial \(p\)-primary character is trivial on the \(p\)-primary part of at least one tile lattice, and all tile lattices it sees have the same \(p\)-primary part, then there is repetition. In particular it suffices that, among the tiles with the largest \(p\)-primary dual exponent \(p^u>1\), the secondary \(p\)-Smith factor be constant. It can be \(1\), but need not be.
2. **One unbounded valuation and sparse other valuations.** If the common scalar period divides \(p^a\prod_{\ell=1}^t q_\ell^{a_\ell}\), where \(p,q_1,\ldots,q_t\) are distinct primes, there is repetition whenever
   \[
                       \prod_{\ell=1}^t (a_\ell+1)
                          < \min(p,q_1,\ldots,q_t).
   \tag{1}
   \]
   In particular the restriction is independent of \(a\). The proof below gives the stronger instance-specific condition using a coordinatewise maximal exponent tuple in a selected \(p\)-primary family.

These address cases of [Robins's 2005 Conjecture 7.1](https://matthbeck.github.io/papers/cottonwood.pdf#page=12) and [Borodzik–Nguyen–Robins Question 1.3](https://arxiv.org/pdf/1306.2644v2#page=1). Neither criterion asserts the general two-prime case; the separate [quadratic-period theorem](robins-planar-lattice-tiling-one-quadratic-prime.md) allows all primes and any secondary factors when one valuation is at most two.

## 1. Primary notation

In the finite scalar quotient \(G\), Chinese remaindering gives \(G=\prod_r G_r\) with \(G_r=(\mathbb Z/r^{a_r})^2\). Each tile factors into cosets \(v_{i,r}+H_{i,r}\) in these Sylow components. Put \(D_{i,r}=H_{i,r}^{\perp}\), a subgroup of the dual \(r\)-plane. Denote the two invariant factors of such a dual group by \(r^u,r^b\), \(0\le b\le u\). If \(z\) belongs to \(D_{i,r}\) and has full order \(r^u\), then
\[
             D_{i,r}=\langle z\rangle+G_r^\wedge[r^b].
\tag{2}
\]
In fact the \(r^b\)-torsion of \(D_{i,r}\) already has the full ambient size \(r^{2b}\), and the sum on the right then has order \(r^{u+b}\). Thus a full-order character together with the two invariant factors uniquely determines the corresponding subgroup. The Fourier partition identity at any nontrivial character \(\chi=\prod_r z_r\) is
\[
 0=\sum_{i:\,z_r\in D_{i,r}\ {\rm for\ all}\ r}
           \prod_r \frac{z_r(v_{i,r})}{|D_{i,r}|}.
\tag{3}
\]
This is also [BNR Theorem 1.6](https://arxiv.org/pdf/1306.2644v2#page=2).

## 2. The two-prime visible-subgroup criterion

Fix a nontrivial \(p\)-character \(z\) as in part 1, and let \(\mathcal I\) be the nonempty family of all tiles with \(z\in D_{i,p}\). Their \(D_{i,p}\) coincide. Multiply (3) by their common \(p\)-index, and invert in the \(q\)-factor, using (3) for every \(q\)-character including the trivial one. Writing \(z(v_{i,p})=\zeta_{p^u}^{\,t_i}\), this gives
\[
             \sum_{i\in\mathcal I}\zeta_{p^u}^{\,t_i}
                        \mathbf 1_{v_{i,q}+H_{i,q}}(y)=0
                      \qquad(y\in G_q).
\tag{4}
\]
For any fixed \(y\), the integer coefficient totals at the \(p\) exact exponent classes in each residue modulo \(p^{u-1}\) are all equal. This follows from the monic polynomial \(\Phi_{p^u}(X)=\sum_{j=0}^{p-1}X^{jp^{u-1}}\), by first reducing the exponents to \(0,\ldots,p^u-1\). Choose an exact phase of any tile in \(\mathcal I\) and compare it in (4) with the phase obtained by adding \(p^{u-1}\). This is a nonempty signed relation between \(q\)-coset indicators, with every participating coefficient \(+1\) or \(-1\).

Such a relation cannot have all its underlying \(q\)-subgroups distinct. To see this, choose among its participants a \(q\)-dual group with largest exponent \(q^v\), and among those one with largest secondary factor \(q^d\). For \(v>0\), Fourier transform the relation at one of this group's order-\(q^v\) characters. Multiply by \(q^{v+d}\); all terms but the ones with this exponent and secondary factor vanish modulo \(q\). By (2) there is only one underlying subgroup among the remaining terms. If all subgroups were distinct, this leaves one signed root of unity, a unit in the nonzero cyclotomic ring modulo \(q\), which is impossible. If \(v=0\), all \(q\)-subgroups are the same already, and an individually nonzero constant indicator cannot give the relation. Thus two original tiles in \(\mathcal I\) repeat the \(q\)-subgroup and, by construction, also the \(p\)-subgroup.

For the stated corollary choose \(z\) of order \(p^u\) in any largest-exponent \(D_{i,p}\). Every tile it sees has the same exponent and, by hypothesis, the same secondary factor; apply (2). More generally, uniformity is only needed in the visible primary fibre, not among all largest-exponent tiles.

## 3. The sparse-prime criterion

Assume the tiling has no repetition. We can delete unused primes and choose a distinguished active \(p\) (one dividing a tile index). If the original distinguished prime was unused, choosing another only decreases the left side of (1) and cannot decrease its right side. The single-prime case also follows by the Fourier argument in §2, or by [BNR Theorem 5.5](https://arxiv.org/pdf/1306.2644v2#page=14).

Among all \(p\)-dual groups take the largest exponent \(p^u\), then the largest corresponding secondary factor \(p^b\). Fix one such \(D_p\) and let \(\mathcal T\) be the tiles with this \(D_p\). Set \(H_p=D_p^\perp\) and \(s_i=v_{i,p}+H_p\) for these tiles. For \(i\in\mathcal T\), write \(q_\ell^{v_{i,\ell}}\) for the exponent of its \(q_\ell\)-dual group. Choose a target tile \(i_0\) whose exponent tuple \((v_\ell)_\ell\) is coordinatewise maximal in \(\mathcal T\), and put \(N=\prod_\ell(v_\ell+1)\). It is enough to assume \(N<\min(p,q_1,\ldots,q_t)\).

For each \(\ell\), choose a full-order character \(w_\ell\in D_{i_0,q_\ell}\), using the trivial character if \(v_\ell=0\). A tile in \(\mathcal T\) contributing to the tuple \((w_\ell)\) has local exponents at least the target tuple, hence exactly that tuple by maximality. By (2), its \(q_\ell\)-groups have at most \(v_\ell+1\) possibilities. Since all contributing tiles already share \(D_p\), the no-repetition hypothesis implies that at most \(N\) tiles contribute to any tuple.

We now choose the tuple more carefully. For a finite \(r\)-group \(E\) of exponent \(r^v\), \(v>0\), and a proper subgroup \(L<E\), the fraction of its full-order elements lying in \(L\) is at most \(1/r\). Put \(E'=E[r^{v-1}]\); if the dimensions of the images of \(L,E\) in \(E/E'\) are \(j,k\), that fraction is exactly
\[
             \frac{|L|}{|E|}\frac{1-r^{-j}}{1-r^{-k}}
                          \le \frac1r
\tag{5}
\]
because \(j\le k\) and \([E:L]\ge r\).

Choose the \(w_\ell\) independently and uniformly from their full-order sets. Consider a competitor \(i\in\mathcal T\) whose product coset outside the \(p\)-factor is disjoint from the target's. In some coordinate \(\ell\), the two \(q_\ell\)-cosets are disjoint. The difference of their representatives is not in \(H_{i,q_\ell}+H_{i_0,q_\ell}\), so it is nontrivial as a character on \(E=D_{i,q_\ell}\cap D_{i_0,q_\ell}\). Conditional on this competitor contributing at the tuple, \(w_\ell\) is uniform among the full-order elements of this \(E\), and the components are still independent. If that conditioning event is empty, discard the competitor. A disjoint component cannot have \(v_\ell=0\) under positive-probability conditioning, since its two exponent-one groups would be trivial and its cosets whole. Thus by (5), the conditional probability of the competitor matching the target's exact phases in all the \(q_\ell\) coordinates is at most \(1/q_\ell\).

Sum this probability bound, weighted by each competitor's probability of contributing. The sum of the latter probabilities over all competitors is at most \(N-1\), since the target always contributes and there are at most \(N\) contributors. Hence the probability that any disjoint competitor matches all the target's phases is at most \((N-1)/\min_\ell q_\ell<1\). Fix a tuple where none does. This step is needed: agreement at one character alone does not imply that two cosets intersect. Every contributor sharing all exact target phases now has a product coset that meets the target outside the \(p\)-factor. Such a competitor must have \(s_i\ne s_{i_0}\), by disjointness of the original tiles.

Choose a full-order \(z\in D_p\) for which the target phase \(z(s_{i_0})\) differs from the \(p\)-phase of every such competitor. This is again possible by (5) and the union bound, since the phase-zero subgroup of a nonzero difference \(s_i-s_{i_0}\) is proper, and there are at most \(N-1<p\) competitors.

Finally, apply (3) at \(z\prod_\ell w_\ell\), multiply by \(p^{u+b}\prod_\ell |G_{q_\ell}|\), and reduce modulo \(p\). The \(p\)-exponent is \(p^u\) in every visible tile, and terms of lower \(p\)-secondary factor vanish. Equation (2) ensures that the surviving \(p\)-group is \(D_p\). The relation is in the tensor product of \(\mathbb F_p[X]/\Phi_{p^u}(X)\) with the rings \(\mathbb F_p[Y_\ell]/\Phi_{q_\ell^{v_\ell}}(Y_\ell)\) for \(v_\ell>0\), and the coefficient of each tile's exact phase monomial is a unit in \(\mathbb F_p\). Indeed before reduction the cyclotomic rings tensor over \(\mathbb Z\) to the composite cyclotomic ring: the natural map is onto for coprime orders and both sides are free of the same rank. The cases \(v_\ell=0\) merely give constant phases.

In each variable at most \(N\) different powers occur. In the quotient by \(\Phi_{r^j}\), a collection of powers omitting at least one exact exponent class from each residue modulo \(r^{j-1}\) is linearly independent and extends to a basis: omit one of the missing powers per residue and use the all-ones cyclotomic relation in that residue to eliminate it. The condition \(N<r\) guarantees the omission for each variable, including \(r=p\). Therefore the distinct occurring tensor phase monomials are independent. By the choices of \((w_\ell)\) and \(z\), the exact tensor monomial of the target occurs just once, with nonzero coefficient. This is the final contradiction.

**Scope and priority.** These are structural criteria within the Robins problem, not a resolution of arbitrary periods. BNR supply the Fourier identity and the maximal-exponent Smith and prime-reduction method; their Theorem 5.5 uses a prime-power smaller Smith factor at one global numerical maximal exponent with their prescribed ordering, rather than the fibre-local condition of §2 or the distinguished-prime condition of §3. [Feldman–Propp–Robins](https://doi.org/10.1007/s00454-010-9272-1) study Cartesian lattice tiles; arbitrary orientations within the Sylow planes are allowed here. [Cremona–Koymans](https://arxiv.org/pdf/2601.03212v3) study homogeneous covers, not disjoint translated partitions. Targeted literature searches revealed no exact match to the two criteria. The previously derived primitive-character averaging criterion depends on the divisors of the full maximal exponent; (1) instead leaves one valuation unrestricted.
