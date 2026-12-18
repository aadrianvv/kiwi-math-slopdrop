# A three-copy obstruction for rational planar Steinhaus lattices

A lattice \(L\subset\mathbb R^2\) has a Steinhaus set if some subset of the plane meets every isometric copy of \(L\) in exactly one point. Equivalently it is a common transversal for all the centered rotated and reflected lattices, where being a transversal means meeting **every coset** of a lattice in exactly one point. No measurability is imposed. This is the planar case of the existence question in Jackson–Mauldin's [survey](https://www.cambridge.org/core/journals/bulletin-of-symbolic-logic/article/abs/survey-of-the-steinhaus-tiling-problem/C2B13EA8C85AF239964FEE25D83FDDA4), §4, pp. 355–356.

**Theorem.** Suppose \(L\) is a full-rank planar lattice whose Gram form is rational up to scalar. After similarity regard \(L\) as a lattice in an imaginary quadratic field \(K\subset\mathbb C\). Put \(L_2=L\otimes_{\mathbb Z}\mathbb Z_2\) inside \(K_2=K\otimes_{\mathbb Q}\mathbb Q_2\), and let \(\mathcal O_2\) be the maximal integral order there. There exist three pairwise commensurable isometric lattices of shape \(L\) with no common transversal if and only if
\[
                  2\ \text{is inert in }K
       \quad\text{and}\quad
                  L_2\ \text{is not a fractional }\mathcal O_2\text{-ideal}.
\tag{1}
\]
In the obstructed case the three copies can be rotations alone, hence \(L\) has no Steinhaus set. In other cases the conclusion is only the existence of a transversal for each commensurable triple; it does not assert a Steinhaus set or rule out larger obstructions.

## 1. Rational normalization and the exact finite criterion

Identify the Euclidean plane with \(\mathbb C\), and divide a basis \((\ell_1,\ell_2)\) by \(\ell_1\). The resulting basis is \(1,\tau\) with
\[
           \Re\tau=\frac{\langle\ell_1,\ell_2\rangle}{|\ell_1|^2}\in\mathbb Q,
       \qquad
           (\Im\tau)^2=\frac{\det\operatorname{Gram}(\ell_1,\ell_2)}
                                    {|\ell_1|^4}\in\mathbb Q_{>0}.
\]
Thus the rational span is \(K=\mathbb Q(\tau)\), an imaginary quadratic field. Changing the chosen basis only rescales this embedded lattice by a nonzero element of \(K\), preserving the ideal condition in (1).

For any commensurable triple, undo the first shape isometry to make its first lattice \(L\). All three then have the same rational span \(K\). Each other centered copy is \(uL\) or \(u\overline L\) with \(u\in K^\times\), \(u\bar u=1\): the form of a Euclidean linear isometry is complex multiplication possibly followed by conjugation, and the image of \(1\in L\) lies in \(K\). Translations of individual copies are irrelevant to a common transversal of their full coset families.

For commensurable lattices \(L^{(1)},L^{(2)},L^{(3)}\) of equal covolume set
\[
                    J=\sum_i L^{(i)},\qquad N=\bigcap_i L^{(i)} .
\]
The sum is discrete and full-rank, since a common integer denominator puts all \(L^{(i)}\) in one finite-index enlargement of \(L^{(1)}\); \(N\) is full-rank as well. The finite quotient \(J/N\) contains the equal-order subgroups \(L^{(i)}/N\). We use **Loukaki–Spyridakis, Theorems A and B**, [arXiv:2606.14319v1](https://arxiv.org/html/2606.14319v1#S1). In this notation there is no common transversal exactly when the three Sylow 2-subgroups of \(L^{(i)}/N\) are nontrivial cyclic and **each pair** is a direct-sum decomposition of the Sylow 2-subgroup of \(J/N\). Theorem A is applied in \(J/N\), where the triple intersection is zero; Theorem B is the lattice version. In particular the obstruction is set-theoretic, not just a measurable-tiling obstruction. Conversely a finite common transversal within \(J\) gives an ambient one by adding a half-open fundamental parallelepiped of \(J\), as explained in that paper.

Writing \(J_2=J\otimes\mathbb Z_2\) and similarly for the other lattices, sums and intersections commute with this operation by flatness over \(\mathbb Z\). The finite local quotients \(L^{(i)}_2/N_2\) and \(J_2/N_2\) identify with the corresponding Sylow 2-subgroups. This lets us test the criterion without controlling odd-prime behavior of the copies.

## 2. Inert nonideal lattices give obstructed rotation triples

When \(2\) is inert, \(K_2\) is the unramified quadratic extension of \(\mathbb Q_2\), with uniformizer 2 and residue field \(\mathbb F_4\). The \(\mathcal O_2\)-span of \(L_2\) is \(2^m\mathcal O_2\) for some integer \(m\). Multiply locally by \(2^{-m}\), then by the inverse of a unit lying in the rescaled lattice. Such a unit exists by the definition of this span. The normalized lattice contains \(1\) and is contained in \(\mathcal O_2\), so it has form
\[
                           \mathbb Z_2+2^k\mathcal O_2,\qquad k\ge0:
\]
indeed \(\mathcal O_2/\mathbb Z_2\) is free of rank one (use an integral basis containing \(1\)). The image of the normalized full-rank lattice in that quotient is \(2^k\) times the quotient. The nonideal hypothesis is precisely \(k\ge1\).

Choose \(a\in\mathcal O_K\) with reduction in \(\mathbb F_4\setminus\mathbb F_2\), and set \(u=a/\bar a\). This is a global element of norm one, hence gives a Euclidean rotation, and locally at 2 is a unit. Conjugation on the residue field is Frobenius, so \(u\bmod 2\) has order three. Use the rotations \(L,uL,u^2L\); they are commensurable since \(u\in K\), and the same local scalar normalization commutes with them. Their normalized completions are
\[
                      \mathbb Z_2 u^i+2^k\mathcal O_2,\qquad i=0,1,2.
\]
The three residues of \(u^i\) give the three distinct lines in the two-dimensional \(\mathbb F_2\)-space \(\mathcal O_2/2\mathcal O_2\). Any two of the primitive generators consequently form a \(\mathbb Z_2\)-basis of \(\mathcal O_2\). Each pair sums to \(\mathcal O_2\) and intersects in \(2^k\mathcal O_2\). Modulo the common intersection the three cyclic submodules of order \(2^k\) are pairwise complementary; (1)'s obstruction follows from Theorem B. Since all translates of these three lattices are isometric copies of \(L\), no Steinhaus set exists in this case.

For example, if \(d>0\) is squarefree, \(d\equiv3\bmod 8\), and \(m\) is any nonzero integer, take \(L=\mathbb Z+m\sqrt{-d}\,\mathbb Z\). For \(\omega=(1+\sqrt{-d})/2\) one has \(\mathcal O_2=\mathbb Z_2+\omega\mathbb Z_2\), and \(\sqrt{-d}=2\omega-1\), hence \(k=1+v_2(m)\). The prime 2 is inert by the quadratic discriminant \(-d\equiv5\bmod8\). The construction includes all even-conductor orders in any inert imaginary quadratic field, and applies to arbitrary rational-Gram lattices with the same local nonideal condition, not only to rectangles or orders.

## 3. No other commensurable triple obstruction

The vertices of the \(\mathrm{PGL}_2(\mathbb Q_2)\) tree are homothety classes of rank-two \(\mathbb Z_2\)-lattices in \(K_2\); adjacency is represented by inclusions of index 2. This is a trivalent tree, and relative elementary divisor exponents \(a\le b\) give distance \(b-a\) (see [Casselman's tree notes](https://ncatlab.org/nlab/files/CasselmanOnBruhatTitsTree2014.pdf)). If the finite obstruction holds, the three cyclic subgroups \(L^{(i)}_2/N_2\) have the same order \(2^s>1\) and \(J_2/N_2\cong(\mathbb Z/2^s)^2\). Thus \(N_2=2^sJ_2\) by the index and the annihilator. For any pair, lifts of its two cyclic generators form a basis of \(J_2\) by reduction mod 2. In that basis the two lattices are the two coordinate choices \(\mathbb Z_2\oplus 2^s\mathbb Z_2\) and \(2^s\mathbb Z_2\oplus\mathbb Z_2\); their relative exponents are \(-s,s\). Consequently the three vertices make an equilateral triple of positive edge lengths.

The local norm-one multiplication group, enlarged by conjugation, has the following invariant sets in the tree.
- In the **split** case \(K_2=\mathbb Q_2\oplus\mathbb Q_2\) the group preserves the axis apartment (a geodesic line): multiplication is diagonal, and conjugation interchanges the two axes.
- In the **ramified** case every norm-one element is a unit (its valuation equals its conjugate's), and both unit multiplication and conjugation fix the lattice vertices of \(\mathcal O_2\) and of its maximal ideal \(\mathfrak p\). These vertices are distinct and adjacent, since \(2\mathcal O_2\subsetneq\mathfrak p\subsetneq\mathcal O_2\) with \([\mathcal O_2:\mathfrak p]=2\). The group therefore preserves their edge.
- In the **inert ideal** case \(L_2=2^m\mathcal O_2\) is fixed, because norm-one elements are units and conjugation preserves the ideal.

In the first two cases the three candidate vertices all have the same distance to the invariant line or edge \(S\). This is incompatible with the equilateral triple just obtained. Indeed, its three connecting geodesics form a tripod, with a vertex as center and three distinct first edges, with common arm length \(s\). If the center is off \(S\), two arms go away from \(S\), adding \(s\) to the initial distance, and one starts toward \(S\), so adds at most \(s-2\). If the center is on \(S\), at least one first edge belongs to \(S\) and at least one leaves it (all three directions are used, and a line or edge has at most two of them). An arm leaving immediately ends at distance \(s\), whereas an arm starting along \(S\) ends at distance \(\le s-1\). In the inert ideal case the vertices coincide, again impossible. Theorem B now gives a common transversal in all nonobstructed cases.

**Attribution and scope.** The general finite and lattice obstruction criterion is the prior Loukaki–Spyridakis theorem; their §8 examples concern equal covolume, not a single rotational orbit. The calculation here realizes that criterion on every inert local nonideal shape at every conductor depth and excludes it on the other local isometry orbits. The familiar \(\sqrt{-3}\) rectangle occurs in the earlier maximal-order Steinhaus companion, §4. Jackson–Mauldin's survey Theorem 2.11 concerning some integer-sided rectangles is a positive result in \(K=\mathbb Q(i)\), hence compatible and in a different local case. No claim is made about full Steinhaus existence in the nonobstructed cases.
