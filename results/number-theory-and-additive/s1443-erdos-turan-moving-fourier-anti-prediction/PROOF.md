# Bounded two-sum multiplicity: moving Fourier profiles and anti-prediction

A cap-sensitive obstruction, not the Erdős–Turán conjecture. Write \(e(t)=e^{2\pi i t}\), with probability Haar measure on every compact group. A \(B_2[g]\) subset has at most \(g\) unordered two-term representations of each element, including the diagonal. Set \(K=2g\). The ordered count \(R_A(n)\) is between 0 and \(K\).

Call a class of nonzero finite coefficient vectors **tight up to rearrangement** if, after normalizing to Euclidean norm one and listing the coefficients in decreasing order of modulus,
\[
 \sup_{c}\sum_{k>m}|c_k|^2\longrightarrow0.
\]
Examples include uniformly bounded \(\|c\|_p/\|c\|_2\) for any fixed \(0<p<2\), and bounded Shannon entropy of the normalized squared masses. Indeed the \(k\)-th mass is at most \(1/k\), so the latter tail is at most entropy divided by \(\log(m+1)\).

**Theorem A (moving tests).** For every \(g\) and every such tight class there is \(\beta>0\) such that, for every nonempty finite \(B_2[g]\) set \(A\subset\mathbb Z\), \(F(\theta)=\sum_{a\in A}e(a\theta)\), and \(P(\theta)=\sum_k c_k e(n_k\theta)\) with distinct integer \(n_k\) and coefficients from that class,
\[
 \int |P|\,|F|^2\ge\beta\|c\|_2 |A|. \tag{1}
\]
Thus \(\|PF\|_2\ge\beta\|c\|_2\sqrt{|A|}\) by Cauchy, and \(\|PF^2\|_2\ge\beta\|c\|_2 |A|\).

**Theorem B (bounded prediction budget).** Given \(g,c_*>0\) and a tight class, there are constants \(\delta,\eta>0\), \(L<\infty\) such that, whenever \(A\subset\mathbb Z_{\ge0}\) is \(B_2[g]\), \(X\ge1\), and \(A(x)=|A\cap[0,x]|\ge c_*\sqrt x\) for every \(x\ge X\), then for every integer \(N\ge LX\), every integer \(0\le h\le\delta N\) and every filter \((p_0,\ldots,p_h)\) from that class,
\[
 \sum_{n=h}^{N}\left|\sum_{k=0}^h p_k R_A(n-k)\right|^2
       \ge\eta N \sum_{k=0}^h|p_k|^2 . \tag{2}
\]
In particular a hypothetical bounded-representation asymptotic basis (which has \(A(x)\ge c\sqrt{x}\) eventually for every \(c<1\) by counting ordered pairs) could not linearly predict its ordered counts from its recent past in mean square with \(p_0=1\) and a bounded \(\ell^p\)-budget for any fixed \(p<2\), or even with bounded entropy of the normalized squared coefficients. With bounded \(\ell^1\)-budget a fixed fraction of the errors are bounded away from zero because each error is at most \(K\|p\|_1\). These assertions allow *both* the lags and the coefficients to depend on \(A,N\). In the bounded \(\ell^1\) case one can also allow an intercept with \(o(N)\) total variation on \([h,N]\): apply the positive-fraction result to the filter multiplied by \(1-z\), whose first coefficient stays 1 and whose budget at most doubles, then use consecutive differences.

## 1. Countable moving profiles

Here is a sequential proof of (1), with the weighted version needed for (2). Let \(A_j\subset\mathbb Z\) be finite or countable \(B_2[g]\) sets, with positive summable weights \(w_{j,a}\). Put
\[
 F_j=\sum_{a\in A_j}w_{j,a}e(a\theta),\qquad
 M_j=\sum_{a\in A_j}w_{j,a}^2>0,\quad d\sigma_j=M_j^{-1}|F_j|^2\,d\theta.
\]
Then \(\sigma_j\) is a probability with density of \(L^2\) norm at most \(\sqrt K\): Cauchy on the at most \(K\) terms contributing to each Fourier coefficient of \(F_j^2\), then Parseval. Let \(P_j=\sum_k c_{jk}e(n_{jk}\theta)\) have distinct integer frequencies and tight normalized coefficients ordered by decreasing modulus. Take a subsequence with a constant number of terms or a number tending to infinity. Require only that for each fixed integer word \(d_j=\sum_k r_k n_{jk}\) (finitely supported \(r\)),
\[
 \sup_{a,a+d_j\in A_j}|w_{j,a+d_j}/w_{j,a}-1|\longrightarrow0, \tag{3}
\]
with empty suprema read as zero. For constant weights this imposes no restriction.

Pass to a further subsequence where \(c_{jk}\to c_k\) coordinatewise (thus \(\sum|c_k|^2=1\) by tightness) and the truth value of \(d_j=0\) stabilizes for every word. Quotient the free abelian group on the indices by the subgroup of eventually zero words, obtaining a countable torsion-free abelian group \(\Gamma\); torsion-freeness follows from the integer evaluations. Distinct indices give distinct elements \(\gamma_k\). For each \(d\in\Gamma\) fix a representing word and denote its integer evaluation by \(d_j\), choosing \(0_j=0\). All equalities and inequalities of distinctness in any fixed finite list of words hold eventually just as in \(\Gamma\).

Choose \(a\in A_j\) with probability \(w_{j,a}^2/M_j\) and form the random set \(C_j=\{d\in\Gamma:a+d_j\in A_j\}\). For words not yet defined at index \(j\) use any placeholder outside the finite coordinates at issue, always including 0. Extract a weak subsequential limit \(C\) in the compact metrizable space \(\{0,1\}^\Gamma\). It contains 0 and almost surely is \(B_2[g]\) in \(\Gamma\), by the countably many finite forbidden patterns. For any fixed \(d\in\Gamma\) and nonnegative Borel function \(H\),
\[
 \mathbb E[1_{d\in C} H(C-d)]=
 \mathbb E[1_{-d\in C} H(C)]. \tag{4}
\]
Indeed for bounded cylinders, change the finite-coordinate root from \(a\) to \(a+d_j\), using eventual compatibility and (3), then pass to the limit. Extend by the monotone class theorem. In particular for every nonnegative Borel transport \(m\),
\[
 \mathbb E \sum_{d\in C}m(C,d)
       =\mathbb E\sum_{d\in C}m(C-d,-d).
\]

**Finite-cluster lemma.** Almost surely \(C\) is finite. For any finite \(D\subset\Gamma\) containing 0, mark the sites \(b\in C\) satisfying \(b+D\subset C\). On the event of an infinite set with finitely many but at least one mark, let each root send total mass one uniformly to the marked sites. Expected sent mass is at most one, so the probability of being a marked root on this event is zero (infinite incoming mass). Taking the countable intersection over \(D\), on an infinite \(C\) every finite pattern \(D\subset C\) containing 0 recurs infinitely often. Starting with \(D=\{0\}\), recursively replace \(D\) by \(D\sqcup(D+b)\) with \(b\notin D-D\) chosen from these marks. After \(k\) steps this gives \(2^k\) distinct subset sums of \(k\) increments, hence \(2^{k-1}\) distinct unordered complementary pairs with the same sum, impossible for \(2^{k-1}>g\).

By the same mass transport, on finite clusters
\[
 \mathbb E H(C)=\mathbb E\frac1{|C|}\sum_{d\in C}H(C-d).
\]
Now let \(m_\Gamma\) be Haar probability on the compact character group \(\widehat\Gamma\) and define
\[
 d\nu(\chi)=\mathbb E\left[\frac1{|C|}
   \left|\sum_{d\in C}\chi(d)\right|^2\right]\,dm_\Gamma(\chi). \tag{5}
\]
This is a probability with density of \(L^2\) norm at most \(\sqrt K\) by the same cap argument on each finite cluster and Jensen. It is equivalent to Haar measure. Indeed a finite nonzero character polynomial involving frequencies in a finitely generated torsion-free subgroup is nonzero a.e.: the subgroup is free abelian of finite rank, the evaluations on a basis have Haar torus law by character orthogonality, and the zero set of a nonzero Laurent polynomial there is null by induction and Fubini. This applies to every realization in (5).

For any fixed \(d\), (3) and rerooting give
\[
 \int e(d_j\theta)\,d\sigma_j
 =\frac{\sum_{a,a+d_j\in A_j}w_{j,a}w_{j,a+d_j}}{M_j}
 \longrightarrow \Pr(d\in C)
 =\int \chi(d)\,d\nu .
\]
Thus continuous functions of any fixed finite list of phases converge in integral to the corresponding functions on \(\widehat\Gamma\), by uniform trigonometric approximation. Apply this to absolute values of finite truncations of \(P_j\). The tail error in each integral is at most \(\sqrt K\) times the Euclidean tail norm, by Cauchy on the respective Haar spaces. Consequently
\[
 \lim_j \int |P_j|\,d\sigma_j
    =\int \left|\sum_k c_k\chi(\gamma_k)\right|\,d\nu>0. \tag{6}
\]
The series is nonzero in \(L^2(m_\Gamma)\) by orthogonality, and \(\nu\) is equivalent to \(m_\Gamma\). Starting with a sequence tending to zero in (1) would contradict (6), proving Theorem A.

A further consequence is uniform positive \(\sigma_j\)-mass on intersections of a fixed number of moving arc constraints \(e(n_{jk}\theta)\in I_{jk}\) of ambient Haar measure at least a fixed positive number, under (3) for those frequencies. Remove zero frequencies, extract convergent arc endpoints and lengths, and repeat the finite-phase argument for both Haar and \(\sigma_j\). Each remaining one-coordinate marginal under \(m_\Gamma\) is Haar on the circle, so all limiting arc boundaries are null also under \(\nu\). The limiting intersection has positive \(m_\Gamma\)-measure and hence positive \(\nu\)-measure. No uniform bound on the sizes of the individual finite clusters in (5) is asserted.

## 2. Passing from the circle to a long interval of counts

Assume (2) fails uniformly. Take counterexamples with \(N=N_j\ge j X_j\), \(h=h_j\le N_j/j\), \(\sum |p_k|^2=1\) and left side \(o(N_j)\). Put \(H=\max(1,h)\), and let \(Y=Y_j\) tend to infinity so that \(H+X_j\) plus the left side in (2) is \(o(Y)\) and \(Y=o(N)\). Suppress \(j\) in the following notation:
\[
 T_s(\theta)=P(e^{-1/s}e(\theta)) F(e^{-1/s}e(\theta))^2,\quad
 P(z)=\sum_{k=0}^h p_k z^k,\quad F(z)=\sum_{a\in A}z^a.
\]
At scale \(s=Y\), \(w_a=e^{-a/Y}\) satisfies (3) for all fixed words in the filter frequencies, since \(h=o(Y)\), even after reordering. The damped filter has Euclidean norm \(1+o(1)\) and is still tight after normalization. Also
\[
 M_Y=F(e^{-2/Y})\ge e^{-2}c_*\sqrt Y.
\]
Thus (6) precludes \(\|T_Y\|_1=o(\sqrt Y)\). In the other direction for every \(s\ge1\),
\[
 \|T_s\|_1\le \|P(e^{-1/s}e(\cdot))\|_2
       \|F(e^{-1/s}e(\cdot))^2\|_2
       \le K(1-e^{-2/s})^{-1/2}=O_K(\sqrt s)
\]
by the pointwise cap on \(R_A\).

We show \(\|T_Y\|_1=o(\sqrt Y)\) by smooth removal of the coefficients outside \([h,N]\), without any \(\ell^1\)-bound on \(p\). We use the elementary estimate that the multiplier with symbol \(b(n/S)\) on the circle, \(S\ge1\), has \(L^1\) operator norm at most
\[
 C(\|b\|_{L^1(\mathbb R)}+\|b'\|_{L^1(\mathbb R)}+\|b''\|_{L^1(\mathbb R)})
\]
for the smooth, rapidly decreasing symbols below. Indeed its kernel is bounded by \(S\|b\|_1+\|b'\|_1\) by sampling over successive intervals, and after multiplication by \(|1-e(\theta)|^2\) by \(S^{-1}\|b''\|_1\) by summing absolute second differences via two applications of the fundamental theorem of calculus. Integrate the better bound, splitting at circle distance \(1/S\) from 0.

Take smooth cutoffs \(0\le\psi,\xi\le1\), with \(\psi=1\) on \([0,1]\), supported in \([-2,2]\), and \(\xi=0\) on \((-\infty,1/2]\), \(\xi=1\) on \([1,\infty)\). The low part of \(T_Y\) cut by \(\psi(n/H)\) is the corresponding multiplier on \(T_H\) with symbol \(b(n/H)\), \(b(u)=\psi(u)\exp((1-H/Y)u)\), since all the Fourier coefficients are \(e^{-n/s}\sum_k p_k R_A(n-k)\), with \(R_A(n)=0\) for \(n<0\). Its \(L^1\) norm is \(O_K(\sqrt H)=o(\sqrt Y)\). The high part cut by \(\xi(n/N)\) is the multiplier on \(T_{2Y}\) with symbol \(b(n/N)\), \(b(u)=\xi(u)e^{-Nu/(2Y)}\). Its displayed multiplier bound tends to zero since \(N/Y\to\infty\) and the support starts at \(1/2\), so its \(L^1\) norm is \(o(\sqrt Y)\). For large \(j\) the cutoffs have disjoint support on nonnegative frequencies; the remaining middle symbol \(1-\psi(n/H)-\xi(n/N)\) lies in \([0,1]\) there and vanishes outside \([h,N]\). Its \(L^2\) norm applied to \(T_Y\) is \(o(\sqrt Y)\) by Parseval and the choice of \(Y\). The contradiction proves Theorem B.

## 3. Fixed-cardinality elementary alternative

For filters with at most \(m\) nonzero terms there is a direct stronger support estimate: for every nonzero \(f\in\ell^q(\mathbb Z)\) supported on any \(B_2[g]\) set \(A\), \(1\le q\le\infty\),
\[
 \|p*f\|_q\ge c(g,m)\|p\|_2\|f\|_q.
\]
Indeed an increasing path in \(A\) whose successive positive jumps are from a prescribed set of at most \(m\) integers has length bounded in terms of \(g,m\). A subpath of one site contains a proper zero-dimensional cube. If every subpath of \(L\) sites contains a proper \(k\)-cube, split a longer path into more than \(m^{L-1}\) disjoint consecutive blocks of \(L\) sites. Two have identical entire step words; a \(k\)-cube in one and its translate in the other give a proper \((k+1)\)-cube. Take \(2^{k-1}>g\) as in §1. Now normalize the filter and order its nonzero exponents increasingly. Along a putative countersequence pass to a fixed number of terms and convergent coefficient vector, pruning the entries with limit zero (cost \(o(\|f\|_q)\) by Young). Writing \(n_*\) for the largest remaining exponent and \(p_*\) for its coefficient, restrict the convolution to \(A+n_*\) and translate back. The resulting operator on \(\ell^q(A)\) is \(p_* I+D\); each off-diagonal term looks strictly forward by a jump \(n_*-n_k\). Thus \(D\) is uniformly nilpotent by the path bound and has norm at most \(\sqrt m\); as \(|p_*|\) stays bounded below, the finite geometric inverse is uniformly bounded. This proves the assertion. This alternative does not by itself yield the arbitrary tight-tail estimate in Theorem A.

## Scope

Positive bounded sequences need not admit any good predictor with these budgets. The argument does not prove that the ordered counts of an asymptotic basis do admit such a predictor. In particular it does not solve the Erdős–Turán conjecture, nor does it prove that every \(B_2[g]\) set has zero lower square-root density.
