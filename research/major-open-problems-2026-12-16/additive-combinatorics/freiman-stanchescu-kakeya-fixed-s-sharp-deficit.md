# The sharp deficit power in Freiman–Stanchescu's few-sums Kakeya problem

## 1. Statement and exact relation to the published problems

For a finite integer set \(A\) and a sum label \(s\in A+A\), put
\[
 A_s=A\cap(s-A),\qquad D_s=2\cdot A_s-s=\{a-b:a,b\in A,\ a+b=s\}.
\]
Here \(2\cdot A_s=\{2a:a\in A_s\}\), not \(A_s+A_s\). For \(n\ge1\) and \(k\ge2\), let \(F_k(n)\) be the largest size of \(\bigcup_{s\in S}D_s\), over \(|A|=n\) and \(S\subseteq A+A\) of size \(k\), whenever such \(S\) exists. Let \(F_k^{\rm pop}(n)\) be the version in which \(S\) consists of \(k\) sum labels with the largest ordered representation counts, using any tie-breaking.

**Theorem.** Fix \(k\ge2\) and put \(d=\lceil\log_2 k\rceil\). For all sufficiently large \(n\),
\[
 c_k n^{1-1/d}\ \le\ kn-F_k(n)\ \le\ kn-F_k^{\rm pop}(n)\
 \le C_k n^{1-1/d}.
 \tag{1}
\]
The upper bound on \(F_k(n)\) applies without assuming the labels are the most popular. The lower construction satisfies the most-popular requirement under every tie-breaking. In addition, if a set and family of labels have deficit at most \(H n^{1-1/d}\), then for any fixed \(0<\eta<1\), all but \(\eta n\) points of \(A\) are contained in boundedly many translates of one proper rank-\(d\) generalized arithmetic progression of size \(\Theta_{k,H,\eta}(n)\). Its steps are \(d\) of the differences \(s-s_0\) for a fixed \(s_0\in S\). A local relation lattice has rank exactly \(k-1-d\) at scale comparable to \(n^{1/d}\), and the \(k\) label vectors remain distinct modulo \(2\) in its free quotient.

Freiman's contributed problem in [Croot–Lev (2007), §4.10](https://math.haifa.ac.il/seva/Papers/Montpr.pdf#page=17) asks for the largest restricted difference set given the number of restricted sums and points, and for the structure of extremizers. When \(S=\{a+b:(a,b)\in G\}\), enlarging \(G\) to all pairs whose sum is in \(S\) shows that \(F_k(n)\) is exactly its numerical extremum. Freiman and Stanchescu's [2007 paper, §4.2, pp. 147–148](https://doi.org/10.7169/facm/1229618746) specifically proposes sharp estimates and extremal structure for the \(k\) most popular labels when \(k\ge4\). Their prior results treat one and two labels in the integers and the three-label planar hexagon, with the sharp planar upper bound \(3n-\sqrt{3n}\) and equality characterization at certain sizes. Their [2009 sequel](https://doi.org/10.7169/facm/1261157808) proves near-hexagonal structure for three prescribed centers and odd planar lattice points. Its final conjecture about lifting near-extremal integer sets to a planar set with a sharp comparison is different from the progression covering here. The general sum-difference estimates of Bourgain and of Katz–Tao cited in the introduction of the 2007 paper address a different regime in which the number of labels grows with \(n\). The same authors' [*Sets with several centers of symmetry* (2011)](https://doi.org/10.1142/S1793042111004174) gives the exact numerical maximum and equality structure for four centers in the planar lattice, as stated in the [authors' institutional abstract](https://cris.tau.ac.il/en/publications/sets-with-several-centers-of-symmetry/). Its planar arbitrary-label numerical extremum and the integer one coincide: embed integers on a coordinate line, and conversely project any finite planar instance to integers by a sufficiently separated radix preserving all sum/difference equalities. Thus four arbitrary labels are prior as well. The new claim is the matching power of the deficit and the local-rank/covering result for every fixed \(k\ge5\), including the most-popular version; the unified proof also works at smaller \(k\). This is not an exact deficit constant, an equality classification, or a resolution of geometric Kakeya. The 2011 paper's first-page publisher preview was accessible; later pages were not available in the sources checked, so its potential incidental discussion of larger \(k\) was not fully inspected. Focused searches did not locate the fixed-\(k\ge5\) power in prior work.

## 2. From near-disjoint difference fibres to local rank

Write \(S=\{s_0,\ldots,s_j\}\), \(j=k-1\), and \(\Delta=kn-|\bigcup_i D_{s_i}|\). Since each fibre has cardinality \(|A_{s_i}|\le n\),
\[
 n-|A_{s_i}|\le\Delta,\qquad
 |D_{s_i}\cap D_{s_h}|\le\Delta\quad(i\ne h).
 \tag{2}
\]
Indeed the deficit includes all individual cardinality deficits and also the duplicate excess \(\sum_i|D_{s_i}|-|\bigcup_iD_{s_i}|\).

For equal-size finite sets write \(\rho(X,Y)=|X\triangle Y|/2=|X\setminus Y|\). It is a metric invariant under common bijections. With \(v_i=s_i-s_0\), composing the two reflections shows that \(\rho(A,A+v_i)\le2\Delta\), because \(\rho(A,s_i-A)=n-|A_{s_i}|\). Consequently for
\[
 \psi:\mathbb Z^j\longrightarrow\mathbb Z,\qquad
 \psi(u)=\sum_{i=1}^j u_i v_i,
\]
one has \(\rho(A,A+\psi(u))\le2\Delta\|u\|_1\). If \(\Delta=0\), a nonzero \(v_i\) would preserve a nonempty finite set of integers, which is impossible. For \(\Delta\ge n/(64j)\) the required lower bound on the deficit already holds. Otherwise put
\[
 R=\left\lfloor\frac{n}{8\Delta}\right\rfloor,\qquad
 L=\left\lfloor\frac R{2j}\right\rfloor.
\]
Here \(R\ge4j\), \(L\ge1\) and \(L\ge n/(64j\Delta)\).

No two distinct labels have \(s_h-s_i=2\psi(u)\) for \(\|u\|_1\le R\). Indeed their difference fibres would overlap at every value \(2a-s_i\) with \(a\in A_{s_i}\) and \(a+\psi(u)\in A_{s_h}\), giving overlap at least
\[
 n-2\Delta-2\Delta R>\Delta.
 \tag{3}
\]
The two initial losses are the missing points of \(A_{s_i}\) and \(A_{s_h}\); the additional loss is bounded by the translation distance. This contradicts (2).

Let \(V\subseteq\mathbb R^j\) be the real span of all \(u\in\ker\psi\) with \(\|u\|_1\le L\), and put \(K'=V\cap\mathbb Z^j\). Thus \(K'\subseteq\ker\psi\), using the real-linear extension of \(\psi\), and \(K'\) is primitive: if a nonzero integer multiple of a lattice vector is in \(K'\), the vector itself is in \(K'\). Consequently \(\mathbb Z^j/K'\) is free of rank \(j-\dim V\). Denote the standard vectors by \(e_1,\ldots,e_j\) and let \(e_0=0\).

The images of \(e_0,\ldots,e_j\) in \(\mathbb Z^j/(2\mathbb Z^j+K')\) are all distinct. If two coincided, one would have \(e_h-e_i=2u+w\) for \(w\in K'\). Write \(w\) as a real linear combination of an independent basis of short integer relations spanning \(V\). Subtracting twice an integer combination of those basis vectors and adjusting \(u\) by that same integer combination leaves \(w'\) with coefficient magnitudes at most 1, hence \(\|w'\|_1\le jL\). The adjusted \(u'\) has \(\|u'\|_1\le(2+jL)/2\le R\), and \(2\psi(u')=s_h-s_i\), contradicting (3). Thus
\[
 j-\dim V\ge \lceil\log_2 k\rceil=d.
 \tag{4}
\]

Choose \(d\) coordinate vectors independent modulo \(V\). A box using those coordinates, each running from 0 to \(\lfloor L/d\rfloor\), maps injectively under \(\psi\): the difference of two box points has \(\ell^1\)-norm at most \(L\), so if it is a kernel relation it belongs to \(V\), and independence forces it to be zero. All its images \(t\) have \(|A\cap(A+t)|\ge n-2\Delta L\ge n/2\). Since \(\sum_t |A\cap(A+t)|=n^2\), the box has size at most \(2n\). In particular \(L\le d(2n)^{1/d}\). Combined with the lower bound on \(L\), this proves
\[
 \Delta\ge \frac{1}{128jd}\,n^{1-1/d}.
 \tag{5}
\]
The proof also works verbatim for subsets of a fixed torsion-free abelian group, interpreting \(\psi\) in its real extension from the finitely generated subgroup spanned by the \(v_i\). Only the integer version is needed here.

## 3. A construction whose labels are genuinely the most popular

Let \(X_N=[0,N-1]\cup[4N,5N]\) in the integers, \(N\ge2\). The sum ranges of the two same-interval types and of the cross type are pairwise disjoint. In the cross range, the convolution of intervals of lengths \(N,N+1\) has its maximum \(N\) at exactly two consecutive labels, \(5N-1,5N\). Including both orders gives representation count \(2N\). Each same-interval count is at most \(N+1<2N\).

In \(X_N^d\) the representation counts factor. Thus there are exactly \(2^d\) most popular labels, every coordinate being \(5N-1\) or \(5N\), and each has exactly \((2N)^d\) representations. Their differences are disjoint across labels because \(D_s\subseteq 2\mathbb Z^d-s\) and the \(2^d\) labels have distinct parity vectors. For any \(k\) of them the union has \(k(2N)^d\) elements.

The map \(x\mapsto\sum_{\ell=1}^d x_\ell B^{\ell-1}\), with integer \(B>10N+1\), preserves all these counts in the integers. In fact it is injective on the finite sumset and on the finite difference set separately: the highest nonzero digit in a difference of two candidate vectors cannot be canceled by lower digits, whose absolute values are at most \(10N\). Choose \(N=\lfloor(n^{1/d}-1)/2\rfloor\). The construction has \((2N+1)^d\le n\) points. Add any required further points successively, each more than twice the current maximum. All newly created sums at a step are distinct apart from order and are larger than the previous largest sum, so they never have multiplicity above two and never alter the highest labels. For large \(n\), \(2N>n^{1/d}-3\), giving
\[
 kn-k(2N)^d\le 3kd\,n^{1-1/d}.
\]
This completes (1).

## 4. Proper progression covering at the sharp deficit scale

Suppose \(\Delta\le H n^{1-1/d}\) for fixed \(H\), and take \(n\) sufficiently large. Then the preceding scale \(L\) satisfies \(L\asymp_{k,H} n^{1/d}\), using (5) and the definition of \(L\) for both inequalities. If the rank \(j-\dim V\) in (4) were \(d+1\) or more, the box argument with \(d+1\) independent coordinate vectors would give \((\lfloor L/(d+1)\rfloor+1)^{d+1}\le2n\), which is impossible. This proves the exact local rank assertion and retains distinct labels modulo 2 in that quotient.

Fix \(0<\eta<1\), use the same \(d\) directions \(v_{i_1},\ldots,v_{i_d}\), and let
\[
 B_0=\left\{\sum_{\ell=1}^d t_\ell v_{i_\ell}:0\le t_\ell\le M,\quad t_\ell\in\mathbb Z\right\},
 \quad M=\left\lfloor\frac{\eta^2 L}{4d}\right\rfloor .
\]
The difference box \(P=B_0-B_0\) is proper: any collision between two coefficient vectors in \([-M,M]^d\) gives a kernel relation of norm at most \(2dM\le L\), hence lies in \(V\). Both boxes have cardinality \(\Theta_{k,H,\eta}(n)\). The shift bound gives \(\rho(A,A+b)\le\eta^2 n\) for every \(b\in B_0\). Summing over \(b\), at most \(\eta n\) points \(a\in A\) have \(|(a+B_0)\cap A|<(1-\eta)|B_0|\). From the remaining good points choose a maximal family of disjoint boxes \(a+B_0\). Each contains at least \((1-\eta)|B_0|\) points of \(A\), so the number chosen is bounded in terms of \(k,H,\eta\) only. Any good point's box intersects a chosen one, and hence the point lies in the corresponding translate of \(P\). This proves the asserted structural consequence, without claiming a single progression or a precise optimal shape.