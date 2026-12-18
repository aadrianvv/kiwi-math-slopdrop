# Nearly complete restricted sums with no large small-sum rectangle

## 1. Exact question, result, and priority

T. Tao's contributed §4.9 in E. Croot and V. Lev, *Open problems in additive combinatorics*, CRM Proc. Lecture Notes 43 (2007), pp. 207–233, asks whether finite integer sets \(A,B\) of sizes \(m\ge n\) and an edge set \(G\subseteq A\times B\) of size at least \(\delta mn\), with restricted sumset \(A+_G B\) of size \(<Km\), must admit \(A'\subseteq A,B'\subseteq B\) with sizes at least \(cm,cn\) and full sumset \(|A'+B'|\le Cm\), where \(c,C\) depend only on \(\delta,K\). See [author's PDF, §4.9](https://math.haifa.ac.il/seva/Papers/Montpr.pdf#page=17) and [author's bibliography](https://math.haifa.ac.il/seva/pub_list.html).

**Theorem.** Let \(H:\mathbb N\to(0,\infty)\) be any function tending to infinity. There are sequences \(A,B,G\) as above, with \(n\to\infty\) and \(1\le m/n\le H(n)\), for which:
1. \(G\) is biregular, and \(|G|/(mn)\to1\).
2. \(|A+_G B|/m\to1\). Also \(E(A,B)/(mn^2)\to1\), where \(E(A,B)=\#\{(a,b,a',b'):a+b=a'+b'\}\).
3. For every fixed \(c\in(0,1]\), the infimum of \(|A'+B'|/m\) over \(|A'|\ge cm, |B'|\ge cn\) tends to infinity.

Consequently the answer is negative for every fixed \(\delta\in(0,1)\), \(K>1\), even if the imbalance must grow arbitrarily slowly. In contrast, a bounded imbalance \(m/n\le\Lambda\) does guarantee such a conclusion with \(\Lambda\)-dependent constants. This follows from the existing balanced graph-form theorem, since \(|A+_G B|<K\sqrt{\Lambda}\sqrt{mn}\). See Tao–Vu, [*Additive Combinatorics*, Theorem 2.29](https://math.bme.hu/~gabor/oktatas/SztoM/TaoVu.AddComb.pdf#page=99). The imbalanced energy theorem in their [Theorem 2.35](https://math.bme.hu/~gabor/oktatas/SztoM/TaoVu.AddComb.pdf#page=107) allows explicit losses depending on the size ratio; it does not give the conjectured uniform conclusion.

**Close prior and novelty scope.** Ruzsa's [1996 sum/difference example](https://doi.org/10.1007/978-1-4612-2418-1_21), reproduced explicitly in [Tao–Vu Exercise 2.6.1](https://math.bme.hu/~gabor/oktatas/SztoM/TaoVu.AddComb.pdf#page=111), uses the nonnegative compositions of \(r\) in \(2r\) coordinates and the standard basis. With negative basis vectors as the second summand, restrict to subtracting a positive coordinate. The edge density is \(r/(3r-1)\), by the ratio of the numbers of compositions of \(r-1\) and \(r\), and the restricted sums lie on the nonnegative \(r-1\) layer. Conditional on the size of its support, a uniform composition has a uniform support of size at most \(r\). Thus, by the same missing-coordinate estimate proved below, almost every composition misses a positive fraction of the coordinates touched by any fixed dense subset of the basis. In a missing coordinate the value \(-1\) determines the basis vector subtracted, and hence the original composition. The bare negative answer to §4.9 at some fixed parameters is therefore already a short deduction from Ruzsa's example, though not the explicit assertion of that example. We do not claim first priority for that qualitative consequence.

Two further closely related precursors are [Gyarmati–Hennecart–Ruzsa, *Sums and differences of finite sets*, Theorem 5 and its proof](https://gyarmatikati.web.elte.hu/publ/sumdiffv.pdf#page=9) (negative coordinates in high-dimensional simplices, a uniform bound for \(|X-B|\) with the entire \(B\) under small \(|A+B|\)), and [Gowers–Janzer, *Subsets of Cayley graphs that induce many edges*, p. 5](https://theoryofcomputing.org/articles/v015a020/v015a020.pdf#page=5) (unions of translates of coordinate subspaces, each closed under a different fraction of the basis, in a finite vector space). The point of the theorem here is the simultaneous dense-rectangle obstruction over the integers, with both ratios tending to their ideal values, exact biregularity, and an arbitrarily slowly diverging allowed imbalance. Targeted searches did not locate that combined assertion in earlier work; this is not a certification of priority.

## 2. A family with one independently adjustable common length

Work first in \(\mathbb Z^{r+1}\) with basis \(e_0,e_1,\ldots,e_r\). Write \([D]_0=\{0,\ldots,D-1\}\). Choose \(r\ge4\), \(1\le q<r\), and integers \(L,M,P\ge1\). Let \(k=r-q\). For each \(k\)-subset \(J\subseteq[r]\), put
\[
 A_J=\left\{x_0e_0+\sum_{j\in J}x_je_j:
 x_0\in[PM]_0,\ x_j\in\{2,\ldots,L+1\}\right\}.
\]
Put \(A=\bigcup_{|J|=k}A_J\) and \(B=\bigcup_{j=1}^r B_j\), where \(B_j=e_j+[M]_0e_0\). These unions are disjoint, since the nonzero coordinates among \(1,\dots,r\) determine \(J\) in the first and \(j\) in the second. Define \(G\) by joining \(A_J\) to \(B_j\) exactly when \(j\in J\).

The sizes and degrees are
\[
 m=PM L^k\binom rq,\qquad n=rM,\qquad
 \deg_A=kM,\qquad \deg_B=PM L^k\binom{r-1}{k-1}.
\]
In particular the density is \(k/r\). Each sum along \(G\) with first member in \(A_J\) stays supported on \(J\) in coordinates \(1,\dots,r\). There the \(k\) active digits belong to \(\{2,\ldots,L+2\}\), and the \(0\)th coordinate belongs to \([PM+M-1]_0\). Thus
\[
 \frac{|A+_G B|}{m}
 \le (1+P^{-1})(1+L^{-1})^k.
 \tag{1}
\]
The opposite bound \(k/r\le |A+_G B|/m\) follows because every restricted sum has at most \(|B|=n\) representations.

There is no torsion or change of equalities in passing to integers. Choose an integer radix \(D>\max(PM+M,L+2)\) and map \((x_0,\ldots,x_r)\) to \(\sum_{j=0}^r x_jD^j\). This additive map is injective on \(A\cup B\cup(A+B)\), since every individual coordinate there is an integer between \(0\) and \(D-1\). It preserves exactly the counts needed for \(G\), for all subrectangles, and for energy.

## 3. Every dense rectangle has many different sums

Fix \(c\in(0,1]\) and subsets \(A'\subseteq A,B'\subseteq B\) with \(|A'|\ge cm\), \(|B'|\ge cn\). Let \(T=\{j:B'_j\ne\varnothing\}\), where \(B'_j=B'\cap B_j\). Since each bundle has \(M\) elements, \(|T|\ge cr\). For each \(j\in T\) choose one \(b_j\in B'_j\).

For uniform \(J\) of size \(k\), the variable \(Z_J=|T\setminus J|\) has mean \(\mu=q|T|/r\ge cq\) and variance at most \(\mu\). Indeed the indicators of membership in the uniform \(q\)-subset \([r]\setminus J\) have nonpositive pair covariances, since \(q(q-1)/(r(r-1))\le(q/r)^2\). Put \(w_J=|A'\cap A_J|\). All boxes have size \(m/\binom rq\), so \(\sum_J w_J=|A'|\) and \(w_J\le m/\binom rq\). Weighted Cauchy–Schwarz gives
\[
 \left|\sum_J w_J Z_J-|A'|\mu\right|
 \le \sqrt{|A'|\sum_J w_J(Z_J-\mu)^2}
 \le \sqrt{|A'|m\mu}.
\]

For \(j\in T\setminus J\), the translates \((A'\cap A_J)+b_j\) indexed by \((J,j)\) are disjoint: in coordinates \(1,\ldots,r\), the unique digit 1 is at \(j\), the digits at least 2 occur precisely on \(J\), and the other digits are 0. In each pair translation is injective. All the translates are in \(A'+B'\), giving
\[
 |A'+B'|\ge \sum_J w_J Z_J
 \ge \left(1-\frac{1}{c\sqrt q}\right)\frac{q}{r}|A'||T|.
 \tag{2}
\]
There is no probabilistic choice of boxes, or event uniform over all \(B'\): the computation holds for each deterministic \(T\), with an error depending only on its size and \(|A'|\).

## 4. Parameters, optimal order at fixed density, and energy

For the theorem take \(q=\lfloor\sqrt r\rfloor\), \(L=r^2\), \(P=r\). Let \(r\to\infty\); \(M\) is still free. The edge density tends to 1 and (1) gives the upper bound \((1+1/r)e^{1/r}\). The imbalance is exactly \(L^k\binom rq\), independent of \(M\); thus \(M\) can be chosen large enough for \(m/n\le H(rM)\). This proves the simultaneous assertion for every fixed \(c\) by (2). By Cauchy–Schwarz on the restricted representation counts and the elementary upper bound \(n\) on each full representation count,
\[
 \frac{|G|^2}{|A+_G B|}\le E(A,B)\le mn^2.
\]
This yields the asserted energy limit.

There is also an exact maximal-order obstruction at every fixed \(0<\delta<1<K\) if no specific upper envelope on imbalance is required. Take \(M=1\), \(k=\lceil\delta r\rceil\) and again \(P=r,L=r^2\). Then \(n=r\), the graph density is at least \(\delta\), and (1) is \(<K\) for large \(r\). For \(M=1\), \(|T|=|B'|\), \(\sum_J w_J Z_J\) counts *all* distinct off-\(G\) rectangle sums, and no such sum coincides with an on-\(G\) sum: the former have a digit 1, the latter do not. The on-\(G\) contribution is at most \((1+o(1))m\). The two-sided Cauchy–Schwarz estimate therefore gives the uniform asymptotic
\[
 |A'+B'|=(1-\delta+o(1))\,|A'||B'|
 \qquad\text{for all }|A'|\ge cm,\ |B'|\ge cn .
\]
The error tends to zero for each fixed \(c,\delta\).