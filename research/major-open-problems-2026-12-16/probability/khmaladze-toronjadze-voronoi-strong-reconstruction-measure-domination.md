# Almost-sure Voronoi reconstruction: the exact measure condition

Research proof, 19 December 2026.

[Khmaladze–Toronjadze, Adv. Appl. Probab. 33 (2001), 756–764](https://www.cambridge.org/core/journals/advances-in-applied-probability/article/abs/on-the-almost-sure-coverage-property-of-voronoi-tessellation-the-1-case/346D2BC32E7CE8DFFCB4F529ED9F3FC6) pose almost-sure consistency of the Poisson Voronoi estimator of arbitrary bounded measurable sets and prove the one-dimensional case. [Penrose, Bernoulli 13 (2007), Theorem 5.1](https://arxiv.org/pdf/0711.4486#page=20) gives the all-dimensional result without a boundary assumption when the sampling density is bounded below. [Schneider–Weil (2008), §10.2, Note 7, printed p.482](https://www.math.u-szeged.hu/~kevei/tanitas/irodalom/Schneider%20%26%20Weil%20-%20Stochastic%20and%20Integral%20Geometry.pdf#page=482) explicitly records the general merely-positive-density case as open. We give that case, and the full condition for arbitrary Euclidean sampling and observation measures. There is no condition on the boundary of the reconstructed set.

**Theorem.** Let \(\mu\) be any Borel probability measure on \(\mathbb R^d\), possibly singular or atomic, and \(\nu\) any finite Borel observation measure. For each fixed Borel set \(A\), let \(A_n\) assign a query point the label \({\bf1}_A\) of its nearest among \(n\) i.i.d. samples from \(\mu\), breaking ties by the least sample index. Then
\[
  \nu(A_n\triangle A)\longrightarrow0\quad\text{almost surely for every fixed }A
  \quad\Longleftrightarrow\quad \nu\ll\mu .
  \tag{1}
\]
The almost-sure set is allowed to depend on \(A\). For Lebesgue observation on a bounded window, this recovers the usual union of Voronoi cells up to null sets; the necessary and sufficient condition is positivity almost everywhere of the Lebesgue density of the absolutely continuous part of \(\mu\) there. For an arbitrary locally integrable \(f\ge0\) on \(\mathbb R^d\), the conventional whole-space reconstruction from Poisson intensity \(nf\,dx\) satisfies \(|A_n\triangle A|\to0\) a.s. for every fixed bounded Borel \(A\) if and only if \(f>0\) a.e. The stage processes need not be coupled monotonically.

In addition, for the sampling-measure error \(Z_n=\mu(A_n\triangle A)\), uniformly in \(\mu,A\) and \(0<\delta<1\),
\[
 \mathbb P\bigl(|Z_n-\mathbb E Z_n|>\delta\bigr)
 \le (8/\delta+2)\exp[-c_d(n\delta^2)^{1/3}]. \tag{2}
\]
Weak consistency for these deterministic labels under the sampling measure is classical ([Biau–Devroye (2015), Theorem 18.1](https://luc.devroye.org/Biau%2BDevroye-LecturesontheNearestNeighborMethod-2015.pdf#page=232), the fixed-one-neighbor risk formula); the point here is the strong law, including arbitrary test measures as in (1). The cone geometry used below is the same local geometry as in the usual Stone lemma, but the truncation is by query-centered **probability mass**, not a uniform spatial radius.

## 1. Reverse assignment at small probability mass

Write \(B^\circ(x,r)\) for the open Euclidean ball, with \(B^\circ(x,0)=\varnothing\). For any fixed \(z\) and \(0<q<1\), let
\[
 D_q(z)=\{x\ne z:\ \mu(B^\circ(x,|x-z|))\le q\}.
\]
There is a dimension-only constant \(C_d\) such that
\[
 \mu(D_q(z))\le C_d q. \tag{3}
\]
Indeed partition the nonzero directions about \(z\) into finitely many Borel cones of angular diameter strictly less than \(\pi/3\). For any \(x,y\ne z\) in the same cone with \(|y-z|\le |x-z|\), the cosine law gives \(|x-y|< |x-z|\), including the case of equal distances from \(z\). Thus for each \(x\in D_q(z)\) in a cone, the measure in that cone at radii up to \(|x-z|\), inclusive, is at most \(q\). These radial sections form an increasing chain; take a sequence cofinal in their radii, including the maximal radius if attained. Their union has measure at most \(q\) and covers \(D_q(z)\) in the cone. Sum over the cones. The excluded point \(z\), which could be a heavy atom, will be handled separately.

For a fixed query \(x\), call a sample point \(z\) admissible if \(\mu(B^\circ(x,|z-x|))\le q\). Its probability of admissibility is at least \(q\), even in the presence of distance ties: the first radius at which the *closed* distance CDF reaches \(q\) has open CDF at most \(q\), and all points out to that radius are admissible. Therefore the probability of no admissible sample at \(x\) is at most \((1-q)^n\). If at least one sample is admissible, the first nearest sample using the tie rule is itself admissible by monotonicity in distance.

## 2. Bounded differences, including atoms

For analysis define a modified classifier. On the finite set of atoms of \(\mu\) of mass \(>q\), supply the true label. At other queries use the first nearest admissible sample if there is one, with default label zero otherwise. Call its error \(\widetilde Z_{n,q}\) in observation measure \(\mu\). This auxiliary rule need not be computable from labels alone; it only compares two error random variables.

Replacing a sample \(z\) by \(z'\) changes the modified classifier only where at least one of these two points is admissible, outside the heavy atoms where the output is fixed. Each affected set of queries has \(\mu\)-measure at most \((C_d+1)q\) by (3), the extra \(q\) accommodating the query exactly at \(z\) or \(z'\). Thus the bounded differences constant for its error is \(2(C_d+1)q\). All functions used are measurable: probability mass of variable open balls is Borel by integration of the distance inequality, and comparisons among finitely many sample distances with the index tie rule are Borel.

At a heavy atom we have changed the ordinary rule only if that atom has not been sampled (every sample at the query has the correct label). The expected measure of unsampled heavy atoms is at most \((1-q)^n\) by summing their masses. Outside the heavy atoms there is a possible discrepancy only when no sample is admissible, with integrated expected mass at most \((1-q)^n\) by Fubini. Hence
\[
  \mathbb E|Z_n-\widetilde Z_{n,q}|\le 2(1-q)^n. \tag{4}
\]
McDiarmid's inequality, (4) and Markov's inequality give, whenever \(2e^{-nq}\le\delta/4\),
\[
 \mathbb P(|Z_n-\mathbb E Z_n|>\delta)
 \le (8/\delta)e^{-nq}+2e^{-c_d'\delta^2/(nq^2)}.
\]
Use \(q=\delta^{2/3}n^{-2/3}\). If the condition on \(2e^{-nq}\) fails, the first term before replacing constants is at least one, so the final bound is still true. This proves (2). The cited weak risk formula gives \(\mathbb E Z_n\to0\) since the regression function here takes only the values zero and one. For each fixed \(\delta>0\) the right-hand side of (2) is summable in \(n\), and Borel–Cantelli gives \(Z_n\to0\) a.s.

If \(\nu\ll\mu\) and \(\nu\) is finite, then \(\mu(E_n)\to0\) implies \(\nu(E_n)\to0\) by absolute continuity of the integral of \(d\nu/d\mu\). Take \(E_n=A_n\triangle A\). Conversely, if absolute continuity fails, there is a Borel \(A\) with \(\mu(A)=0\) but \(\nu(A)>0\); no sample is labeled positive, almost surely, and no reconstruction can converge by this rule. This proves (1).

## 3. Whole-space Poisson sampling

If \(f\) vanishes on a set of positive Lebesgue measure, choose a bounded positive-measure Borel portion of that set as the label \(A\). It contains no Poisson sample at any stage, so consistency fails. Suppose instead \(f>0\) a.e., and \(A\subset B(0,R)\). Select small disjoint balls around the points \(\pm L e_i\), \(1\le i\le d\), with \(L\) large enough that every selection of one point from each such ball has convex hull containing \((R+1)B\). The balls lie outside \(A\). Their \(f\)-masses are positive and finite. The probabilities that any of them lacks a site at Poisson stage \(n\) are summable. Thus almost surely for all large \(n\), select one negatively labeled anchor from each. Each anchor has norm at most a fixed \(M\), and for every unit \(u\) at least one anchor \(y\) has \(u\cdot y\ge R+1\).

For every query \(x=tu\) with \(t>M^2+R+1\), that anchor is strictly nearer than any positively labeled site \(z\in A\): \(|x-y|^2-|x-z|^2\le -2t+M^2<0\). The reconstructed union is therefore contained in a fixed ball \(B(0,R_*)\) for all large \(n\), with \(R_*\) deterministic. For queries in this ball, some selected anchor is within \(R_*+M\); hence sites outside \(Q=B(0,2R_*+M+1)\) never win. It suffices to classify using the Poisson sample restricted to \(Q\), with Lebesgue observation in \(B(0,R_*)\). Its sample count is Poisson of mean \(nF\), \(F=\int_Q f\in(0,\infty)\), and conditional on that count the sites are i.i.d. from \(\mu=f\,{\bf1}_Q\,dx/F\).

The probability of having fewer than \(nF/2\) sites is exponentially small. For counts \(m\ge nF/2\), the convergence of \(\mathbb E Z_m\) and the uniform bound (2) give, at any fixed positive error tolerance under \(\mu\), a summable bound of order \(\exp(-c n^{1/3})\). Borel–Cantelli and absolute continuity of Lebesgue measure on \(B(0,R_*)\) with respect to \(\mu\) finish the strong law. For the original bounded-window Poisson question, condition directly on the Poisson count in the window and apply the same summable estimate, with no need for the outside anchors. Distinct-nucleus ties are subsets of bisector hyperplanes and have Lebesgue measure zero, so the tie rule and the closed-cell union have the same measured error. This localization works for an arbitrary coupling across stages, and also covers locally integrable intensities of infinite total mass. \(\square\)
