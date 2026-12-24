# Twin zeros of the two-parameter simple random walk have an exact power exponent

**Research draft, 19 December 2026.** [Khoshnevisan–Révész (2010), *Zeros of a two-parameter random walk*, §4 Question 6, final author PDF p. 18](https://www.math.utah.edu/~davar/PPT/ZERO2PARWALK/Version8.pdf#page=18) ask whether the number of twin zeros in each proportional wedge tends to infinity almost surely. We prove that it does, and determine the almost-sure power exponent under both readings of their printed definition. This is separate from the [largest zero square](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/3354ebe13de0c252aa5e91e571d1fe92b492ba41/research/major-open-problems-2026-12-16/probability/khoshnevisan-revesz-largest-zero-square-finite-sharp-tail.md) in Question 1.

Let \(S(i,j)=\sum_{u=1}^{i}\sum_{v=1}^{j}X_{u,v}\) for independent symmetric signs, as in the original paper. A site is even when its coordinate product is even. For \(0<\epsilon<1\) use the original wedge
\[
  D(\epsilon,N)=\{(i,j)\in\mathbb Z_+^2:\ \epsilon i<j<i/\epsilon,\quad 1<i<N\}.
\]
Fix a distance bound \(b\ge2\), with \(b=100\) in the source. Call a site a **zero with a zero neighbor** if it is even, both it and another site at lattice distance \(1\) through \(b\) are zeros, and the distance is the \(\ell^1\) distance. Let \(d_0(\epsilon,N)\) be the number of such sites in the wedge. The printed definition literally only asks for the first site to be even, and for **another nearby site** to be zero; it does not explicitly require the first to be zero. Let \(d_*(\epsilon,N)\) count this printed, weaker interpretation. Then almost surely, simultaneously for all \(0<\epsilon<1\),
\[
   d_0(\epsilon,N)=N^{1/2+o(1)},\qquad
   d_*(\epsilon,N)=N^{1+o(1)}.
 \tag{1}
\]
No normalized count distribution or asymptotic prefactor is asserted.

## 1. Upper bounds

For \(i,j\) in the wedge with \(i\) large, both \(j\) and each coordinate of a possible neighboring zero are comparable to \(i\). For any distinct such pair, at least one of the two defining partial-sum rectangles has an exclusive strip containing \(\ge c_\epsilon i\) independent signs (an additional row or column suffices). The other rectangle itself has \(\ge c_\epsilon i^2\) signs. Conditioning on all variables outside the exclusive strip in the first of these rectangles, its chance of having sum zero is at most \(C_\epsilon i^{-1/2}\) by the binomial mass bound; the other rectangle's zero event is already determined by those variables and has unconditional probability at most \(C_\epsilon/i\). Thus the probability both sites are zero is at most \(C_\epsilon i^{-3/2}\). There are \(O_\epsilon(i)\) choices of \(j\) and a bounded number of offset choices, so \(\mathbb E d_0(\epsilon,N)\le C_{\epsilon,b}\sqrt N\). For the printed count, each nearby zero can be assigned at most \(O_b(1)\) even sites, and the nearby zeros lie in a box of radius \(C_\epsilon N+b\). Its expected number of zeros is \(O_{\epsilon,b}(N)\), by \(\Pr(S(i,j)=0)\le C/\sqrt{ij}\) for positive indices and the deterministic axes if included. Hence on dyadic \(N\) both upper exponents in (1) follow by Markov and summability with any fixed positive power slack, and monotonicity in \(N\) interpolates.

## 2. A marked second moment in a future proportional square

Fix \(\lambda\in(\epsilon,1)\). Let \(\mathcal F_M\) reveal all signs in \([1,M]^2\). Choose even \(i,j\) in \([\lambda N,N-4]\), and set
\[
     U_i(j)=\sum_{u=i+1}^{i+2}\sum_{v=1}^j X_{u,v},\qquad
     E_{i,j}=\{S(i,j)=0,\ U_i(j)=0\}.
\]
On \(E_{i,j}\), the two even sites \((i,j),(i+2,j)\) are zeros and their distance is 2. The first is in \(D(\epsilon,N)\); in fact both are in it for sufficiently large \(N\), by the proportional slack. The mark rows are entirely after \(M\), whenever \(M\le\lambda N/2\). Write \(W_N=\sum_{i,j}\mathbf1_{E_{i,j}}\).

Uniformly when \(M\le\lambda N/2\) and \(|S(M,M)|\le N\), the conditional first moment is at least \(c_\lambda\sqrt N\). The base \(S(i,j)\) is the old sum \(S(M,M)\) plus \(ij-M^2\asymp_\lambda N^2\) independent signs. Its target has the required parity because \(ij\) is even, and the old shift is bounded by \(N\), so its zero probability is at least \(c_\lambda/N\) by the elementary binomial local limit bound. The independent mark adds two full fresh rows, and its zero probability is at least \(c/\sqrt N\). There are \(\asymp_\lambda N^2\) candidate pairs. The corresponding upper first moment \(O_\lambda(\sqrt N)\) needs no old-shift restriction.

The conditional second moment is at most \(C_\lambda N\), uniformly in the past. We show the joint bounds explicitly; let \(i\le i'\) and both indices be even.

* If \(i'\ge i+4\), the two mark row strips are disjoint, giving conditional probability at most \(C/N\) for the two marks. Given their **whole** strips, the earlier base still has a conditional zero density at most \(C_\lambda/N\); the later base contains the fresh rectangle of rows \(i+3,\ldots,i'\) and columns \(1,\ldots,j'\), independent of both strips, of the earlier base, and of the old square. Its conditional zero density, even fixing the rest of the later base, is at most \(C_\lambda/\sqrt{N(i'-i-2)}\). Thus the pair contributes at most \(C_\lambda/[N^{5/2}\sqrt{i'-i-2}]\). Sum this over \(j,j'\) (at most \(N^2\) choices) and over \(i<i'\) using \(\sum_{i<i'-2}(i'-i-2)^{-1/2}=O(N^{3/2})\).
* If \(i'=i+2\), the marks are still independent and cost at most \(C/N\). Conditional on their whole strips, the two base constraints become constraints on partial sums in the **same first \(i\) rows** at columns \(j,j'\), with an arbitrary prescribed shift at the later-row base. When \(j\ne j'\), the difference columns lie beyond the old square and give an independent density at most \(C_\lambda/\sqrt{N|j-j'|}\), after imposing the base density at the smaller column index, at most \(C_\lambda/N\). The result \(C_\lambda/[N^{5/2}\sqrt{|j-j'|}]\) sums to \(O(1)\) over the \(O(N)\) adjacent row pairs and all \(j\ne j'\). For \(j=j'\) impose just one base constraint and both marks; \(C_\lambda/N^2\) also sums to \(O(1)\).
* If \(i=i'\) and \(j\ne j'\), both mark constraints use the same two fresh rows. Their joint mass is at most \(C/[\sqrt N\sqrt{|j-j'|}]\) by independence of later columns. The base constraints are independent of these rows, with joint mass at most \(C_\lambda/[N^{3/2}\sqrt{|j-j'|}]\) by the same decomposition in the first \(i\) rows. The product \(C_\lambda/[N^2|j-j'|]\) sums to \(O(\log N)\). The diagonal \(i=i',\,j=j'\) contributes just the conditional first moment.

The old variables never meet any mark or any of the fresh rectangular differences used above; the only base needing an old contribution has \(\asymp N^2\) unrevealed independent signs. The bounds on all fixed values of the other variables therefore apply without independence assumptions on the base events. The conditional Paley–Zygmund inequality now yields
\[
                   \Pr(W_N\ge c_\lambda\sqrt N\mid\mathcal F_M)\ge p_\lambda>0
                   \quad\text{on }\{|S(M,M)|\le N\}.                 \tag{2}
\]

For use in the printed interpretation, the number \(V_N\) of unmarked \(S(i,j)=0\) among the same even sites has conditional first moment at least \(c_\lambda N\) on this same good shift and conditional second moment \(O_\lambda(N^2)\). In fact for \(i<i'\), omit the marks from the first calculation, and the later base has the independent fresh rectangle of rows \(i+1,\ldots,i'\), giving joint bound \(C_\lambda/[N^{3/2}\sqrt{i'-i}]\); its sum is \(O(N^2)\). For \(i=i'\) the independent column difference gives \(C_\lambda/[N^{3/2}\sqrt{|j-j'|}]\) off the diagonal, with summed contribution \(O(N)\). The diagonal is \(O(N)\). Therefore also
\[
                   \Pr(V_N\ge c'_\lambda N\mid\mathcal F_M)\ge p'_\lambda>0
                   \quad\text{on }\{|S(M,M)|\le N\}.                \tag{3}
\]
Each of these \(V_N\) sites produces a distinct even site \((i+2,j)\) in the wedge with a nearby zero, regardless of the shifted site's own value.

## 3. Every sufficiently large horizon

Take \(N_k=2(k!)^2\), \(M=N_{k-1}\), so all hypotheses in §2 hold eventually except possibly the old-shift condition. Since the old sum has \(M^2\) independent bounded signs, Hoeffding gives
\[
           \Pr(|S(M,M)|>N_k)\le 2\exp[-N_k^2/(2M^2)]
                              =2e^{-k^4/2}.
\]
Thus the old-shift condition holds eventually a.s. Apply (2) along this mesh. For each window of \(L_k=\lceil B\log k\rceil\) consecutive mesh indices ending at \(k\), the probability of **all** failures together with all corresponding good old-shift events is at most \((1-p_\lambda)^{L_k}\), by recursive conditioning: each good shift is measurable before its own attempt and each success count by that attempt's terminal square. Take \(B\) large and apply Borel–Cantelli. Eventually every such window contains a success, and since \(\log N_{k-L_k}/\log N_k\to1\), monotonicity of the wedge count gives lower exponent at least \(1/2\), including between mesh horizons. The same argument using (3) and the injective shift gives lower exponent at least one for \(d_*\). Together with §1 this proves (1) for each fixed \(\epsilon\). A countable dense set of \(\epsilon\)'s suffices for simultaneous validity, because the wedges are nested in \(\epsilon\).
