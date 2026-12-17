# Meunier's stable Kneser conjecture for pairs at arbitrary large stability

Research draft, 17 December 2026. Large-stability theorem cold-checked independently. The separate low-uniformity calculation is not needed for that theorem.

**Theorem.** For integers \(r\ge2,\ s\ge4r-6\) and \(n\ge s(2s+4r-3)\),
\[
 \chi\bigl(\mathrm{KG}^r(n,2)_{s\text{-stab}}\bigr)
     =\left\lceil\frac{n-s}{r-1}\right\rceil.                \tag{1}
\]
This is [Meunier (2011), Conjecture 2](https://arxiv.org/pdf/0912.4748#page=6) with \(k=2\) and \(s\ge r\), under the displayed sufficient ranges. The graph \(G\) on a cyclically ordered set of \(n\) points, whose edges are pairs at cyclic distance at least \(s\), is the circular complete graph \(K_{n/s}\). The chromatic number above is precisely the least number of edge colors of \(G\) with no monochromatic matching of size \(r\).

## 1. Color barriers from Tutte–Berge

Suppose \(G\) has such an edge coloring with \(q<\lceil(n-s)/(r-1)\rceil\) colors, and let \(G_i\) be the spanning graph of each color (isolated vertices included). The Tutte–Berge matching formula gives a set \(A_i\) for which
\[
 |A_i|+b_i=\nu(G_i)\le r-1,\qquad
 b_i=\sum_{\text{components } C\text{ of }G_i-A_i}\lfloor |C|/2\rfloor .
\]
This is the standard equivalent form of \(\nu(G_i)=\min_A (n+|A|-o(G_i-A))/2\), with \(o\) the odd-component count. The classical maximum-matching formula is due to Claude Berge, *Sur le couplage maximum d’un graphe*, C. R. Acad. Sci. Paris **247** (1958), 258–259; see also [West, *A Short Proof of the Berge–Tutte Formula and the Gallai–Edmonds Structure Theorem*](https://www.sciencedirect.com/science/article/pii/S0195669811000187). There is no assumption of bipartiteness.

Let \(U\) be the set left after removing \(\bigcup A_i\), \(m=|U|\), and \(b=\sum_i b_i\). Then
\[
 m\ge n-\sum_i|A_i|\ge n-q(r-1)+b\ge s+1+b.             \tag{2}
\]
Every matching in \(G[U]\) has size at most \(b\): its color-\(i\) portion is a matching in \(G_i-A_i\), of size at most \(b_i\). Also
\[
 |E(G[U])|\le (2r-1)b.                                   \tag{3}
\]
Indeed each component \(C\) of \(G_i-A_i\) has size at most \(2r-1\), and \(\binom{|C|}{2}\le(2r-1)\lfloor |C|/2\rfloor\). Sum over all components and colors. Neither color classes nor vertex covers are assumed disjoint; their original edge sets are disjoint, and the bound on the size of the union uses the correct inequality direction.

## 2. A circular gap and truncated matching force a contradiction

In the ambient circle, each point has at most \(2(s-1)\) nonneighbors other than itself. Therefore \(|E(G[U])|\ge m(m-2s+1)/2\). Combining this with (2), (3), and \(b\le m\) gives \(m\le 2s+4r-3\) (divide by \(m>0\)). The \(m\) successive cyclic gaps of \(U\) sum to \(n\), so \(n\ge s(2s+4r-3)\ge sm\) forces some gap of length at least \(s\). Cut the cyclic order in that gap and list \(u_1<\cdots<u_m\) along the remaining arc. Every pair of ordinal indices \(j-i\ge s\) is a stable edge: the forward ambient length is at least the ordinal gap, and the reverse length crosses the large outside gap.

Consequently
\[
 {b+2\choose 2}\le {m-s+1\choose 2}\le |E(G[U])|\le (2r-1)b .
\]
For \(b\ge4r-5\), the difference between the leftmost and rightmost expressions is \(\tfrac12(b^2+(5-4r)b+2)>0\). Thus \(b\le4r-6\). If \(b<s\), take the \(b+1\) pairs \(\{u_i,u_{s+i}\}\), \(1\le i\le b+1\). They exist by (2), are stable by the ordinal-gap observation, and are vertex-disjoint because \(b+1\le s\). This contradicts the matching bound in §1.

The boundary \(b=s\) also fails, provided \(s\ge r\). On the first \(2s+1\) ordinal positions take the Hamilton cycle given by adding \(s\) modulo \(2s+1\), valid because \(\gcd(s,2s+1)=1\) and every edge has ordinal difference \(s\) or \(s+1\). Each color component, restricted to these positions, is a set \(B\) of at most \(2r-1<2s+1\) vertices. It covers at most \(2\lfloor |B|/2\rfloor\) cycle edges: a nonempty proper induced subset of the cycle consists of paths and has at most \(|B|-1\) edges. Every cycle edge is covered by one such component and restriction cannot increase cost, giving \(2s+1\le 2b\), a contradiction. This odd-cycle boundary sharpening was observed independently during the cold check. Thus a counterexample must have \(s+1\le b\le4r-6\), impossible in the theorem's range.

For the upper bound select an interval of \(s\) consecutive ambient vertices, containing no stable edge. Partition its complement into bins of at most \(r-1\) vertices. Color each edge by the first bin meeting it. Each color has a vertex cover of size at most \(r-1\), so has no matching of size \(r\); the number of bins is the required ceiling.

## 3. Priority and exact gate

Use \(k\) only for the size of a hypergraph vertex, so \(k=2\) here. [Daneshpajouh (2025), arXiv:2509.22026v1, Theorem 3 and Corollaries 4–5](https://arxiv.org/html/2509.22026v1#S1) proves the exact pair result for **all** \(n\ge2s\) at \((r,s)=(2^{a+1},3\cdot2^a)\), \(a\ge1\), and also at \(r=4,s=5\) for \(3\nmid n\). It discusses the gap in the original multiplicative lemma for larger \(s\); the proof here does not use it. The entire graph case \(r=2,k=2,n\ge2s\) is [Daneshpajouh–Meunier–Mizrahi, Corollary 2](https://arxiv.org/html/2003.08255#S3.SS1). The \(s=r=4\) case used below is part of the [Alon–Drewnowski–Łuczak power-of-two result](https://kam.mff.cuni.cz/~matousek/cla/alon-drewnowski-luczak.pdf#page=4) (Corollary 3.4, as cited in Daneshpajouh). Earlier work on the \(s=r\) conjecture and the \(s<r\) range is otherwise distinct.

[Liu–Turevskii–Wang–Yan, arXiv:2606.24863v3, Theorem 1.5](https://arxiv.org/html/2606.24863v3#Thmtheorem1.5) treats arbitrary fixed set size \(t\) but linear uniformity \(q\ge\gamma n\), \(tq\le n\), \(s\le c(t,\gamma)q\), with numerator \(n-q(t-1)\). Here the uniformity \(r\) is sublinear under the stated sufficient size bound, and the numerator at \(k=2\) is \(n-s\) as required in the \(s\ge r\) range. Compare [Alishahi–Hajiabolhassan](https://arxiv.org/abs/1401.0138) for Turán-number methods in related matching Kneser problems; a matching Kneser graph in which vertices are matchings of a prescribed size is a different object from this edge-color problem. The large-stability range beyond these results is for \(r\ge3\), arbitrary sufficiently separated \(s>r\) and every sufficiently large \(n\), without prime-power or congruence restrictions.

For any \(s\ge r\), the proof reduces a sufficiently large-\(n\) counterexample to a residual covering problem, with \(s+1\le b\le4r-6\). Restrict to the first \(M=s+b+1\) ordinal positions. Every pair of gap at least \(s\) must lie in at least one block obtained by restricting a color component. The blocks have sizes at most \(2r-1\) and total cost \(\sum_B\lfloor|B|/2\rfloor\le b\). They may overlap. This is a necessary covering, not asserted sufficient to extend a coloring to the original \(n\)-cycle. The exact gap remains the impossibility of such a covering at intermediate \(s/r\), or an alternate proof of the coloring bound there.

## 4. Separate small-uniformity consequence: all stability values eventually for \(r=3,4\)

**Corollary.** For \(r=3\) or \(4\) and every \(s\ge r\), (1) holds whenever \(n\ge s(2s+4r-3)\). The case \(r=s=4\) follows from the older power-of-two theorem and is not new; \(r=4,s=6\) and the indicated congruences at \(r=4,s=5\) are also old.

Let \(F\) have vertex set \([M]\) and ordinal-gap edges \(j-i\ge s\). It has exactly \(\binom{b+2}{2}\) edges. To cover them with the residual blocks of §3, a block of cost \(j\) can cover at most the extremal number of edges in a graph with \(2j+1\) vertices and clique number \(\omega(F)\) (padding with isolated vertices). Since a clique of \(t\) vertices spans at least \((t-1)s\) indices, \(M\le(d-1)s\) implies \(\omega(F)\le d-1\). In particular when \(M\le3s\), the caps for costs \(j=1,2,3\) are \(3,8,16\), by Turán's theorem for balanced 3-partite graphs. Cost-zero blocks cover no edges.

One useful two-block obstruction: suppose \(M>2s\), two blocks \(B_1,B_2\) of size \(<M\) cover \(F\), and \(2M-|B_1|-|B_2|\ge2s\). Every vertex of \(F\) has a neighbor, since it is either at least \(s\) after the first or at least \(s\) before the last. Thus \(B_1\cup B_2=[M]\), and both exclusive parts are nonempty because neither block is all of \([M]\). Exclusives across the two parts have ordinal difference at most \(s-1\), since no block covers a pair crossing exclusives. Their combined span is at most \(2s-2\): if its extremes are in different parts, the span is at most \(s-1\); otherwise add the two distances through any point of the other part. Their combined cardinality is therefore at most \(2s-1\), contradicting that it is \(2M-|B_1|-|B_2|\).

If \(r=3\), the residual range is \(s+1\le b\le6\). For \(b=6\), \(M=s+7\le4s\), so a cost-two block has at most nine of the ten possible edges (a \(K_5\) is impossible). Cost one covers at most three. The overall total is at most \(9b/2=27<\binom{b+2}{2}=28\). For \(b=5\), \(M=s+6\le3s\), so the analogous bound is \(4b=20<21\). The only remaining case is \(b=4,s=3,M=8\). The caps \(3,8\) show that 15 necessary edges force two cost-two blocks (one and two cost-one blocks cover at most 14). Their total size is at most 10, so \(2M-10=6=2s\) rules this out by the two-block obstruction.

If \(r=4\), only \(s\ge5\) needs proof, and \(s+1\le b\le10\). For \(7\le b\le10\) with \(b<2s\), we have \(M\le3s\). The largest sums of the caps \(3,8,16\) of costs \(1,2,3\) are respectively \(35,40,48,51\) for \(b=7,8,9,10\), all below the required counts \(36,45,55,66\). These maxima follow by concentrating costs: the increments \(3,5,8\) increase, so moving a unit from the smaller of two positive costs to the larger improves the total if the latter is below three. The only possible \(b\ge2s\) is \(b=10,s=5,M=16\). Then \(M\le4s\) and the 4-partite Turán caps \(3,9,18\) give the bound \(3\cdot18+3=57<66\) by the same concentration. Finally \(b=6\) forces \(s=5,M=12\); the \(3,8,16\) caps show that 28 edges force two cost-three blocks (one cost three plus costs two and one gives 27). Their combined size is at most 14; \(2M-14=10=2s\) contradicts the two-block obstruction. This proves the claimed eventual range.
