# Odd detectors in random dimension three must concentrate on a linear edge star

**Theorem.** Fix \(c\ge15/4\). With high probability the following holds simultaneously over all odd primes \(p\) in \(Y_3(n,c/n)\): every \(\mathbb F_p\) 2-cocycle evaluating nontrivially on integral torsion has an edge contained in more than \(n/100\) of its support triangles. In particular every such detector has linear support. This applies throughout the supercritical range \(c>c_3\) (Linial–Peled's \(c_3\approx3.907\)). It does not assert odd torsion vanishes near the transition: a detector may have such a heavy edge. The initial density cutoff can be used uniformly in the coupled birth process by the optional last paragraph.

The proof refines the connected certificate by a weighted tree enumeration, avoids a field-size factor by using only single-touch forbidden faces, and recovers a factor \(n^{-1}\) from the intrinsic three-dimensional obstruction rather than only excluding logarithmic supports.

## 1. Certificate, forbidden faces, and the necessary excess

Suppose a cocycle detects an integral torsion class and its support has maximum edge codegree \(\Delta\le n/100\). Minimize its support among cocycles supported inside that original support and with nonzero evaluation on the same integral class. Write \(S\) for the resulting triangle support and \(s=|S|\). This restricted minimization retains the codegree bound. As in the high-density theorem, the graph of support triangles connected by present tetrahedra is connected, and the top boundary on rows \(S\) has full rational row rank. Connected components would otherwise give a smaller detector, and an integral primitive left-null vector could be subtracted modulo \(p\) to shrink support without altering the evaluation.

Choose a present alternating witness tree rooted at one triangle of \(S\). Each witness tetrahedron is attached at a previously discovered support facet and discovers between one and three new support facets. It is used only once. There are \(t\le s-1\) such top faces; choose further \(j\le s\) distinct present basis tetrahedra, outside the tree, until their union has row rank \(s\) on \(S\). All selected tetrahedra have at least two support facets (one alone would contradict the cocycle equation), hence use only vertices of \(S\). Their union is connected by shared support facets, and still has the full rational row rank but deficient mod-\(p\) rank. Its relative cokernel thus has odd torsion. The intrinsic three-dimensional obstruction for a private-facet-connected block implies
\[
                         t+j>|V(S)|.
\]
In any preorder of the alternating tree, each witness tetrahedron is specified by its fourth vertex beyond its parent triangle. Every vertex of a tetrahedron is in the parent and one discovered support triangle, and these discovered triangles comprise \(S\) with the root. If \(h\) of the fourth-vertex choices reuse a label already seen, then \(|V(S)|=3+t-h\). Therefore
\[
                              h+j\ \ge\ 4.                    \tag{1}
\]
This holds for every valid representation, regardless of preorder. The chosen cochain need not be gauge-minimal.

Every potential tetrahedron with exactly one support facet is absent, independently of the values or the prime. Every potential tetrahedron with at least two shares an edge between a pair of support facets. The number of the latter is at most \(\sum_e\binom{\deg_S(e)}2\le(3/2)s\Delta\). Counting incidences between support triangles and potential tetrahedra, the number with exactly one is at least
\[
                 s(n-3)-2\sum_e\binom{\deg_S(e)}2
                      \ \ge\ ns(1-3/n-3\Delta/n).             \tag{2}
\]
The factor two suffices since a top face with \(k\ge2\) support facets contributes \(k\le2\binom k2\). The forbidden set in (2) is disjoint from all required witnesses. No enumeration of cocycle labels is used.

## 2. Weighted alternating trees

Let \(F(z)\) be the generating series with \(z\) marking support nodes. A plane shape has weight \(c^t\) times \(\prod\binom3k\) over witness nodes with \(k\) support children, divided by \(\prod b!\) over support nodes with \(b\) witness children. Indeed a witness tetrahedron is specified by its fourth vertex (at most \(n\) choices) and a size-\(k\) subset of its three other faces; order its support children lexicographically. At a support node the witness children are unordered, with distinct fourth-vertex labels, since they are distinct tetrahedra with the same parent face. Permuting these children gives exactly \(b!\) distinct ordered representations, irrespective of interbranch vertex coincidences. This justifies the division even in a count with repeat restrictions, since \(h\) is independent of these permutations. Reconstruction need not give a legal certificate for every code; we count only codes with distinct required tetrahedra and distinct support triangles, bounded above by the unrestricted shape sum.

Remove the root label's at most \(n^3\) choices. Multiplying unrestricted fourth-vertex choices by \((c/n)^t\) yields exactly the specified weights. Summing them by the root gives the formal fixed point
\[
                      F=z\exp\!\left(c((1+F)^3-1)\right).
\]
For \(y>0\), \(z_y=y\exp[-c((1+y)^3-1)]\) satisfies \(F(z_y)\le y\): truncate at finite tree height and iterate the right side from zero, where \([0,y]\) is preserved. Positivity therefore bounds \([z^s]F\le y z_y^{-s}\). This is only an upper bound; no singularity analysis or stochastic branching approximation is required.

## 3. Paying for four old labels or extra faces

By (1), choose some \(k\in\{0,\dots,4\}\) for which at least \(k\) tree choices are repeats and there are at least \(4-k\) extra basis faces. For each plane encoding, requiring \(k\) marked repeat steps costs at most a factor
\[
                    t^k\left(\frac{s+3}{n}\right)^k
\]
relative to the unrestricted fourth-vertex count: pick the positions in the chosen preorder and at each such step choose one of the previously seen at most \(s+3\) labels. When counting representations with at least \(k\) repeats, the weighted division by the support-node factorials remains valid; the marked repeat locations themselves need not be invariant, since we bound all the underlying representations satisfying \(h\ge k\) by this union over their locations.

Mark also \(4-k\) distinct additional basis tetrahedra. Each has a chosen support facet and one of at most \(s+2\) fourth-vertex labels in \(V(S)\) (the edge-connected support has at most \(s+2\) vertices). Their choice and presence thus cost at most \((c s(s+2)/n)^{4-k}\). Sum the remaining basis-witness choices over subsets of the candidate faces having at least two support facets, disjoint from what is already chosen. This costs at most
\[
                 (1+c/n)^{(3/2)s\Delta}
                        \le \exp[(3/2)c s\Delta/n].
\]
Finally absence of all single-touch faces in (2) costs at most \(\exp[-c s(1-3/n-3\Delta/n)]\). All presence and absence factors concern disjoint sets of Bernoulli faces. The marks pay four factors \(1/n\), against \(n^3\) choices of root. There is only a fixed-degree polynomial in \(s\) from positions and old labels.

Consequently the probability of some such detector of size \(s\), simultaneously over all primes, is at most
\[
     \frac{C_c}{n}(s+3)^8 y\,
     \exp\!\left\{s\left[
        \log(1/y)+c\big((1+y)^3-1-1+3/n+(9/2)\Delta/n\big)
                           \right]\right\}.                  \tag{3}
\]
Use \(y=1/14\): \((1+y)^3-1=631/2744<.23\), \(\log14<2.64\). For \(n\ge3000,\ \Delta\le n/100,\ c\ge15/4\) the bracket is at most \(2.64-.724c<-.07\). The sum of (3) over every \(s\ge1\) is \(O_c(n^{-1})\). This proves the claimed support-concentration gate. A minimum detector that is not sparse remains entirely unaddressed by (3); in particular no conclusion of full near-critical odd vanishing follows.

**Optional process version.** Use iid uniform birth times; at any time in a narrow interval \([a/n,\min((1+\rho)a/n,1)]\), required faces are born by the upper endpoint and forbidden faces not by the lower. The same count uses upper \(a(1+\rho)\) for tree and basis factors, lower \(a\) in (2), and unchanged excess. For \(\rho=1/100\) the bracket becomes at most
\[
    2.64+a\big(1.01(.23+.015)-1+.03+3/n\big)<-.06
\]
for \(n\ge3000,\ a\ge15/4\), with a negative term linear in \(a\) beyond that initial value. The marked constants grow only as \(O(1+a^4)\); summing (3) across these geometric intervals (at most \(O(\log n)\), or using the exponential tail in \(a\)) gives \(o(1)\). Hence the support criterion holds at every coupled time after that density, not by assuming monotonicity of torsion.

**References.** The exact deterministic input is the [intrinsic 3D barrier](linial-meshulam-intrinsic-3d-odd-barrier.md); the [large-density proof](linial-meshulam-high-density-odd-vanishing.md) previously used label counting via a rational basis and a cone-normalized forbidden set in all support sizes. [Linial–Peled, *Annals of Mathematics* (2016), Table 1 and Theorem 1.3](https://annals.math.princeton.edu/wp-content/uploads/annals-v184-n3-p03-p.pdf#page=2) give \(c_3\approx3.907\) and its real-homology meaning; their theorem is not a torsion conclusion. Jung's recent determinantal 2-hypertree analysis uses a related forest count, but its model and support dimension differ. Here the four-mark saving comes specifically from the intrinsic three-dimensional relative obstruction and does not rely on a condition on an odd prime's size.
