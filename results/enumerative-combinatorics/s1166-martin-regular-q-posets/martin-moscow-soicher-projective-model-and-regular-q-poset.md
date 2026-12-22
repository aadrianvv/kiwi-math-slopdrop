# The Moscow–Soicher graph from the plane of order four, and its regular Q-poset

Research draft, 19 December 2026. Independently checked; no external peer review.

**Theorem.** Both clauses of [Bill Martin's Problem BCC16.17 (DM330)](https://maths.qmul.ac.uk/~pjc/bcc/allprobs.pdf#page=36), posed in [1997](https://webspace.maths.qmul.ac.uk/p.j.cameron/bcc16.html) and published in Discrete Mathematics 197/198 (1999), have affirmative answers. Fix one of the three hyperoval classes of \(\operatorname{PG}(2,4)\). The vertices of the 672-vertex Moscow–Soicher graph are pairs \((L,O)\), where \(O\) is a hyperoval from either other class and \(L\) is a line disjoint from \(O\). Adjacency has the elementary 43-balance test below. For its natural \(Q\)-polynomial ordering there is a regular \(Q\)-poset with levels of sizes \(1,77,2310,672\), corresponding to the bottom, Witt hexads, unordered intersecting pairs of hexads, and vertices. The level incidence row spaces are the full successive eigenspace sums, of dimensions \(1,56,441,672\). We do not claim independent rows at levels 1 and 2, which was a separate optional strengthening in the problem's remark.

## 1. The geometric model

Put \(\Pi=\operatorname{PG}(2,4)\), and let \(W=\Pi\cup\{\infty\}\) denote its 22-point extension. A hyperoval is a six-point set meeting each line in 0 or 2 points. The 168 hyperovals split into three classes of size 56; two are in the same class iff their intersection size is even. The Witt \(3\)-\((22,6,1)\) design \(\mathcal H\) comprises the 21 lines extended by \(\infty\), and the 56 hyperovals in any one fixed class. See [Ó Catháin, §7](https://www.maths.nuigalway.ie/~padraig/Docs/OCathainHS.pdf#page=10) for the plane-orbit construction, and [Cherlin, §12.1](https://sites.math.rutgers.edu/~cherlin/Paper/census.pdf#page=78) for the even-intersection classes.

Here is also a short way to verify the parity assertion from the orbit construction. Each quadrangle extends to a unique hyperoval: in the normalized quadrangle \(e_1,e_2,e_3,(1,1,1)\), exactly the two points \((1,\omega,\omega^2),(1,\omega^2,\omega)\) avoid all six secants (\(\omega^2+\omega+1=0\)); the line between them misses the quadrangle. Each of the three 56-element \(\operatorname{PSL}_3(4)\)-orbits covers every noncollinear triple once. It therefore covers every pair four times (16 points off its joining line, four per hyperoval containing it) and every point 16 times. Relative to a fixed hyperoval \(O\), the 55 others in its own orbit each meet it in at most two points. They contribute 45 pairs and 90 points counted with multiplicity, so the intersections are 0 or 2. In a different orbit the 20 triples of \(O\) occupy 20 distinct hyperovals (unique extension of any quadrangle). These intersections of size 3 account for all \(15\cdot4\) pairs, so there is no intersection of size 2. They account for 60 of \(6\cdot16\) point incidences, leaving 36 intersections of size 1 and none of size 0.

Call an unordered \(11\mid11\) bipartition of \(W\) odd if either side intersects every hexad oddly (the side choice does not affect parity). Consider its unique side \(U\) avoiding \(\infty\). All lines meet it in 1, 3 or 5 points. If \(n_i\) is the corresponding count, point and pair incidences give
\[
 n_1+n_3+n_5=21,\qquad
 n_1+3n_3+5n_5=55,\qquad 3n_3+10n_5=55.
\]
Thus \((n_1,n_3,n_5)=(5,15,1)\). The unique full line is \(L\), and \(O=U\setminus L\) is disjoint from it. Every other line has exactly one point on \(L\), so meets \(O\) in 0 or 2 points. Hence \(O\) is a hyperoval. Its intersections with the 56 hexad hyperovals must all be odd, since \(L\) meets every hyperoval evenly. This is equivalent to taking \(O\) from either of the other classes. Conversely every such \(L,O\) gives an odd bipartition. Each hyperoval has 15 secants and six exterior lines, so there are \(2\cdot56\cdot6=672\) bipartitions.

To identify the graph, [Soicher's primary 1995 paper, p. 2](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v2i1n1/pdf/#page=2) defines its 672 vertices as unordered pairs of complementary weight-11 supports on the same 22 points. The weight-six supports are the Witt hexads (the octads of the extended binary Golay code through the two deleted positions, with those positions removed). These octads give the standard Steiner design, and the derived design at \(\infty\) is the unique projective plane of order four; the remaining hexads are the hyperovals of one class as above. In the extended code all weights are divisible by four; thus intersections of two supports are even, by the weight identity for their sum. Each original weight-11 support lifts to weight 12 with exactly one deleted position, and each weight-six support lifts to weight 8 with both. Their overlap on the remaining 22 points is therefore odd. Soicher's 672 vertices are consequently exactly the 672 odd bipartitions just described.

A hexad is **balanced** at \((L,O)\) when \(|h\cap(L\cup O)|=3\). Equality of the two weights in Soicher's incidence definition is exactly this balance condition. Adjacency of distinct vertices is that precisely 43 hexads are balanced at both. More generally the number of common balanced hexads is \(47-4i\) at distance \(i\in\{1,2,3\}\), by the same primary source. This geometric description uses only lines and hyperovals of \(\Pi\), with the fixed extra symbol in the line hexads; no code operations are required to construct it.

## 2. Two incidence spans

Use \(X\) for the vertex set, and \(c_h\in\{0,1\}^X\) for the indicator of being **unbalanced** at hexad \(h\) (intersection 1 or 5). Let \(C=(c_h)_{h\in\mathcal H}\) with columns so indexed. Every vertex balances 55 of 77 hexads, hence every row sums to 22. This also follows from the \(3\)-design moments using oddness. For \(\Gamma\), write \(A_0,I\) interchangeably and denote its distance matrices by \(A_i\). Inclusion-exclusion using the balance counts gives
\[
 CC^\mathsf T=22I+10A_1+6A_2+2A_3,\qquad
 (CC^\mathsf T)^{\circ2}=484I+100A_1+36A_2+4A_3 .
\]
Here the entrywise square is the Gram matrix of all columns \(c_hc_j\) with pointwise product and ordered pairs, allowing equality. From the intersection array in Soicher's paper, or the distance recurrence, the distance eigenvalues and Gram eigenvalues are
\[
\begin{array}{c|r|r|r|r}
 A_1&A_2&A_3& CC^\mathsf T &(CC^\mathsf T)^{\circ2}\\\hline
110&495&66&4224&29568\\
26&-9&-18&192&2688\\
2&-9&6&0&384\\
-10&15&-6&0&0
\end{array}
\]
Indeed \(A_2=(A_1^2-28A_1-110I)/18\) and \(A_3=(A_1A_2-81A_1-80A_2)/90\), with \(A_1A_3=12A_2+20A_3\). Let \(E_0,E_1,E_2,E_3\) correspond to the displayed order (multiplicities \(1,55,385,231\)). Thus the single columns span \(E_0\oplus E_1\) and all products span \(E_0\oplus E_1\oplus E_2\), where we name the projection and its image interchangeably. The positive second Gram eigenvalue on \(E_2\), and zero on \(E_3\), also identify the first two nonconstant terms of the \(Q\)-polynomial ordering.

## 3. Restricting to equal-size pair rows

Let \(D\) be the disjointness graph on the 77 hexads, with adjacency matrix \(A\). Distinct hexads intersect in 0 or 2: they meet in at most two; for fixed \(h\), exactly \(15(5-1)=60\) other hexads have a two-point intersection, accounting for all \(6(21-1)=120\) single-point incidences with other hexads. Thus \(D\) is 16-regular. The 16 hexads disjoint from a given \(h\), on its 16-point complement, form a symmetric \(2\)-\((16,6,2)\) design. For a point outside \(h\), its 21 incident hexads meet \(h\) in 30 incidences, so 15 such hexads meet \(h\) and six do not. For a pair outside \(h\), its five incident hexads meet \(h\) in six incidences, hence two such hexads miss \(h\). The design's blocks intersect pairwise in two (its square incidence matrix \(U\) is 6-regular and \(UU^\mathsf T=4I+2J\), hence \(U^\mathsf T U=4I+2J\)). In particular \(D\) is triangle-free. For \(h,j\) intersecting in two, the four points of \(j\setminus h\) are in 24 incidences with the 16 hexads disjoint from \(h\); exactly 12 of these hexads meet \(j\) in two, leaving four disjoint from \(j\). Consequently \(D\) has parameters \((77,16,0,4)\), with adjacency eigenvalues \(16,2,-6\) of multiplicities \(1,55,21\).

Fix a vertex of \(\Gamma\) with chosen side \(U\), and write \(c=(c_h(U))_{h\in\mathcal H}\). For a hexad \(h\), put \(u=|U\setminus h|\in\{6,8,10\}\). For each of the 16 hexads \(j\) disjoint from \(h\) let \(i_j=|j\cap U|\in\{1,3,5\}\). The symmetric design just found gives \(\sum i_j=6u\) and \(\sum i_j(i_j-1)=2u(u-1)\). Therefore
\[
 4(Ac)_h=\sum_{j\sim h}(i_j-3)^2
            =2(u-8)^2+16,\qquad Ac=2c+4\mathbf1 .
\]
In particular, when \(c_k(U)=1\) there are six other unbalanced hexads disjoint from \(k\) and 15 other unbalanced hexads meeting \(k\).

The rows of \(C\) in hexad coordinates lie in the \(16,2\) eigenspace sum of \(A\), since \(A(c-\frac27\mathbf1)=2(c-\frac27\mathbf1)\). Their span equals that sum by the rank 56 in §2. As every row of \(C\) sums to 22 and \(CC^\mathsf T\mathbf1=4224\mathbf1\), it follows that \(C^\mathsf T\mathbf1=192\mathbf1\): their difference from \(192\mathbf1\) is in the row space and annihilated by \(C\). Hence the spectral formula for \(C^\mathsf TC\) on the \(16,2,-6\) eigenspaces is respectively \(4224,192,0\). Equivalently
\[
 C^\mathsf TC=144I+24A+48J.
\]
So the single-column subsets have size 192, and the two-column intersection subsets have size **48** when the hexads meet (72 if disjoint).

Products of intersecting distinct pairs alone still span the whole space of products. For any hexad \(k\), the sum of those products incident to \(k\) is \(15c_k\). If \(h\sim k\) in the disjointness graph, multiply the \(h\)-coordinate of \(Ac=2c+4\mathbf1\) by \(c_k\), to get as functions on \(X\)
\[
 2c_hc_k=\sum_{\substack{j\sim h\\j\ne k}}c_jc_k-3c_k.
\]
Every pair on the right meets, since \(D\) is triangle-free. This eliminates the disjoint products and, by the first identity, the repeated-index products too. Thus all level-2 rows can have the common weight 48, with no loss of span.

## 4. The regular ranked poset and scope

Take a unique bottom, then the 77 hexads, then the 2310 unordered pairs of distinct hexads that meet, then \(X\). Place the bottom below all hexads, each hexad below its pairs, and each pair below the vertices unbalanced at both hexads. Take transitive closure. Every pair lies under 48 vertices. A hexad lies below a vertex exactly when it is unbalanced there: if so, it has 15 pair extensions below that vertex. Thus the specified incidences have the required row spaces by §§2–3, and all covers increase rank by one. This construction uses the more precise relation by pair labels, rather than adding any additional inclusions among equal-size incidence families.

The poset is regular in [Martin's stronger §2.1 convention](https://users.wpi.edu/~martin/RESEARCH/pro.pdf#page=6): each vertex dominates 22 hexads and \(22\cdot15/2=165\) pairs, each hexad below a vertex extends to 15 pairs below it, each pair has exactly two hexads below it, and the counts of higher objects above an object by rank are constant (in particular 60 pairs and 192 vertices above a hexad, and 48 vertices above a pair). The rank-\(i\) incidence matrices \(W_i\) of the stated sizes therefore have constant row sums and
\[
 \operatorname{rowsp} W_i=E_0\oplus\cdots\oplus E_i
 \qquad(0\le i\le3).
\]

Soicher credits the Moscow orbital association scheme as prior and proved the graph's intersection data and incidence counts. The Witt geometry, its hyperoval classes, and the hexad disjointness graph are also classical. Those facts are not claims of novelty. The presented line/exterior-hyperoval vertex model and the regular equal-cardinality spanning incidence construction answer the two questions as asked. Targeted searches under the problem number, author, \(Q\)-poset, and geometric graph name found the original and neighboring constructions, but no exact prior for these claims. The stronger independent-row refinement is not needed.
