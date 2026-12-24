# Distribution-free centered concentration for nearest-neighbor reconstruction with atoms

Research candidate, 19 December 2026; scope corrected after literature review.

Let \(\mu\) be any Borel probability measure on \(\mathbb R^d\), possibly singular or atomic, and let \(A\) be any fixed Borel set. Given \(n\) independent samples from \(\mu\) with deterministic labels \(\mathbf1_A\), let \(A_n\) assign each query the label of its nearest sample, breaking ties by the least sample index. Let \(Z_n=\mu(A_n\triangle A)\). There is a dimension-only constant \(c_d>0\) such that uniformly in \(\mu,A,n\), for \(0<\delta<1\),
\[
 \mathbb P(|Z_n-\mathbb E Z_n|>\delta)\le (8/\delta+2)\exp[-c_d(n\delta^2)^{1/3}].
\tag{2}
\]

The new scope proposed here is the explicit finite-sample bound for arbitrary sampling measures, including atoms and deterministic index ties. The exponent in (2) itself is not new for absolutely continuous laws: [Devroye–Györfi–Lugosi–Walk (2018), Theorem 3](https://luc.devroye.org/Devroye-Gyorfi-Lugosi-Walk-NearestNeighborResidualVariance-2018.pdf#page=5) prove the corresponding concentration for the conditional nearest-neighbor residual statistic when \(\mu\) has a density. For deterministic sign labels \(Y=2\mathbf1_A(X)-1\), its conditional mean equals \(1-2Z_n\), so their theorem directly controls \(Z_n\). Furthermore their §2 records strong universal consistency of that statistic for arbitrary distributions via Devroye–Ferrario–Györfi–Walk (2013), their reference [6]. Independent bounded validation-batch concentration then implies the strong reconstruction law for general measures. Thus we do not claim first proof of that law or of the merely-positive density problem recorded in Schneider–Weil (2008), Note 7, or the original Khmaladze–Toronjadze question. Prior nearest-neighbor cone and concentration techniques also appear in [Devroye–Györfi–Krzyżak–Lugosi (1994)](https://luc.devroye.org/devroye_gyorfi_1994_on_the_strong_universal_consistency_of_nearest_neighbor_regression_function_estimates.pdf). Our proof gives explicit uniform centered concentration via open-ball probability-mass truncation and a heavy-atom correction, avoiding continuous randomized tie-breaking.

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


## Corollary (complete reconstruction convergence)

For each fixed deterministic Borel labeling, the classical fixed-one-neighbor risk formula ([Biau–Devroye 2015, Theorem 18.1](https://luc.devroye.org/Biau%2BDevroye-LecturesontheNearestNeighborMethod-2015.pdf#page=232)) gives \(\mathbb E Z_n\to0\). The bound (2) makes the probability of exceeding any fixed positive error tolerance summable, so \(Z_n\to0\) almost surely for any coupling of the successive sampling stages. If \(\nu\) is a finite Borel observation measure, the same statement with \(\nu(A_n\triangle A)\) holds for every fixed \(A\) precisely when \(\nu\ll\mu\): absolute continuity gives sufficiency, and otherwise take a \(\mu\)-null set of positive \(\nu\)-measure, whose positive label is never sampled. This is included as a consequence of the quantitative bound, not a separate novelty claim. The almost-sure set can depend on \(A\).
