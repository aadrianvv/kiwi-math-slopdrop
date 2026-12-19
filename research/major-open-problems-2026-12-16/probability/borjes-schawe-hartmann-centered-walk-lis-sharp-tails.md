# Both tails of the longest increasing subsequence of a centered walk

Let \(S_j=X_1+\cdots+X_j,\ S_0=0\), for iid centered real increments with \(0<\operatorname{Var}X_1<\infty\), and let \(L_n\) be the longest weakly increasing subsequence of \(S_0,\ldots,S_{n-1}\). The [centered-walk order theorem](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/571eec0e8145a80d891a1ed5501ad810d8a87c27/projects/monotone-subsequences-of-walks/p5a-centered-walks.md) gives \(\mathbb E L_n\asymp a_n=\sqrt n(\log(en))^\theta\), with \(\theta=3/2\) for laws supported in \(h\mathbb Z\) and \(\theta=3/4\) for spread-out laws (some convolution power has a nonzero absolutely continuous component). On nonatomic laws weak and strict increase agree almost surely.

**Theorem.** In either class there are constants \(C_1>1\) and \(c_1>0\) such that, uniformly for large \(n\) and integer thresholds in the indicated ranges,
\[
\begin{array}{ll}
-\log\Pr(L_n\ge k)\ \asymp\
 \displaystyle\frac{k^2}{n(\log(en/k))^{2\theta}},
 & C_1a_n\le k\le n,\\[6pt]
-\log\Pr(L_n\le k)\ \asymp\
 \displaystyle\frac{n(\log(ek))^{2\theta}}{k^2},
 & 1\le k\le c_1a_n .
\end{array}                                                    \tag{1}
\]
All comparison constants can depend on the increment law. At \(k=n\) in the first line the probability is exactly \(\Pr(X_1\ge0)^{n-1}\), and at \(k=1\) in the second it is exactly \(\Pr(X_1<0)^{n-1}\); thresholds outside the possible range \(1,\ldots,n\) are not intended. In particular at the correct scale the upper and lower moderate-deviation orders are respectively \(\exp[-\Theta(x^2)]\) and \(\exp[-\Theta(x^2)]\) at \(L_n\ge xa_n\) and \(L_n\le a_n/x\), for \(x\) beyond fixed constants with \(\log x=o(\log n)\). No affine normalization with positive scale gives a Gumbel limit (negative scale is ruled out by the same reasoning with a finite upper endpoint).

There is also a full speed-\(n\) large-deviation principle for \(L_n/n\) for **every** centered finite-variance law, without an arithmetic or spread-out assumption. Its rate \(I\) is finite continuous, convex and strictly increasing on \([0,1]\), zero at \(0\), and infinity off \([0,1]\). Its exact finite-block characterization is (7) below. In the two sharp-order classes,
\[
 I(t)\asymp \frac{t^2}{(\log(e/t))^{2\theta}} \quad(t\downarrow0).
\]
At the opposite endpoint, for every centered finite-variance law,
\[
 I(1-\varepsilon)=-\log\Pr(X_1\ge0)
     -\frac{\varepsilon}{r}\log(1/\varepsilon)+O_X(\varepsilon),       \tag{2}
\]
where \(r\) is the smallest positive integer such that \(r+1\) increments can have nonnegative total and contain a strictly negative increment with positive probability. E.g. \(r=1\) for Gaussian, symmetric uniform and simple symmetric increments, but \(r=h\) for a centered law on \(\{-h,1\}\) with integer \(h\ge1\). There is no claim of an exact coefficient at \(t\downarrow0\), or of convergence of \(L_n/a_n\).

**Sources and scope.** [Angel–Balka–Peres (2017), Theorem 1 and (2.4)](https://arxiv.org/pdf/1407.2860#page=11) give a much weaker quantitative upper-tail scale and explicitly use the stopping-time amplification reproduced below. Their upper mean is \(n^{1/2+o(1)}\); the sharp mean scales used in (1) come from the linked centered-walk theorem. [Börjes–Schawe–Hartmann (2019), §§II and III.B, Figs. 5–7](https://arxiv.org/pdf/1901.05235#page=5) numerically study precisely the uniform-\((-1,1)\) increment walk with strict LIS (there are no ties); they report approximate powers \(2.9\) and \(-1.6\) in finite-size fits of the logarithm of the **point mass**. Our theorem addresses cumulative probabilities, and the large-deviation result also controls fixed macroscopic intervals, not individual point masses. [Mendonça–Schawe–Hartmann (2020), §III.A and Fig. 5](https://arxiv.org/pdf/1907.00486#page=5) explicitly leave the Gumbel hypothesis for finite-variance walks unsettled after comparing Gaussian and uniform data; the no-affine-Gumbel conclusion answers it negatively in these examples. Targeted searches on these names and the random-walk rate function did not identify previous matching two-sided orders or a speed-\(n\) random-walk LIS principle; the well-known permutation principles concern a different model.

### 1. Three reusable block estimates

For adjacent observation blocks, any increasing chain splits into increasing chains in the individual blocks. The score for the union is therefore no greater than the sum of the block scores. The block scores for disjoint deterministic time intervals are independent, because translating out each starting reading leaves only increments internal to the interval.

There is always an exponential moment at the scale of the mean. As in ABP (2.4), fix an integer \(h\), and stop at the first observation count \(T\) for which \(L_T=h\); the score rises by at most one per observation. If \(L_n\ge jh\), then \(T\le n\) and the score of the suffix of observations \(S_T,\ldots,S_{n-1}\) is at least \((j-1)h\). At the stopping time \(T-1\) for the increment filtration, the suffix has independent fresh increments after subtracting its own initial reading; for each possible remaining length it is stochastically dominated by \(L_n\). Therefore \(\Pr(L_n\ge jh)\le\Pr(L_n\ge h)^j\). Choose \(h=\lceil 2\mathbb E L_n\rceil\). In the sharp-order classes this gives fixed \(c_2,C_2>0\) with
\[
 \sup_n\mathbb E\exp(c_2 L_n/a_n)\le C_2 .
\]
In particular \(\mathbb E L_n^2\le C a_n^2\), and Paley–Zygmund and the mean lower bound give fixed \(b,p_0>0\) with
\[
 \Pr(L_n\ge b a_n)\ge p_0.                                       \tag{3}
\]

**Anchored rich blocks.** In a block of \(M=3m\) increments require the middle \(m\) observations \(S_m,\ldots,S_{2m-1}\) to contain a chain of length at least \(b a_m\) and all the middle displacements from \(S_m\), including at \(2m\), to be at most \(D\sqrt m\) in absolute value. By (3) and Doob's \(L^2\) maximal inequality this event has probability at least \(p_0/2\) for a fixed sufficiently large \(D\). The first and last \(m\)-increment blocks are independent of this event and of each other. Require \(S_m\ge 2D\sqrt m\) and \(S_{3m}-S_{2m}\ge3D\sqrt m\); each has a fixed positive lower probability for all sufficiently large \(m\) by the centered CLT. Then \(S_0\) and \(S_M\) are respectively strictly below and strictly above all the selected middle observations. Thus for constants \(b_A,p_A>0\), each sufficiently large multiple \(M\) of three independently supports an endpoint-to-endpoint chain with at least \(b_Aa_M\) links with probability at least \(p_A\). A link counts one fewer than the number of observations. Such chains concatenate, counting their common endpoint once.

**Confined descending blocks.** For constants \(c_D,p_D>0\), for every large \(M\) the event \(S_M\le-c_D\sqrt M\) has probability at least \(2p_D\) by the CLT. By choosing fixed \(D_1,K_1\) large enough, Doob's inequality and the mean upper bound give simultaneous confinement \(\max_{0\le i\le M}|S_i|\le D_1\sqrt M\) and \(L_M\le K_1a_M\) with the displacement event still having joint probability at least \(p_D\). Require this in successive independent \(M\)-increment blocks. If block \(j\) is \(j-i>2D_1/c_D\) blocks after block \(i\), all observations in \(j\) are strictly below all observations in \(i\), because the starts descend by at least \(c_D\sqrt M\) each time. Use the disjoint observation convention \([iM,(i+1)M)\); the common wall is not doubly counted. Every increasing chain is consequently contained in at most a fixed number \(R\) of consecutive blocks and has length at most \(R K_1 a_M\).

### 2. Inverting the block scales

For the upper tail write \(\rho=k/n\) and \(B_R(\rho)=\rho^{-2}(\log(e/\rho))^{2\theta}\). For each fixed \(A>0\), \(M\sim A B_R(\rho)\) gives \(a_M/(\rho M)\to 2^\theta/\sqrt A\) as \(\rho\downarrow0\). Also \(B_R(\rho)\le n/C_1^2\) if \(k\ge C_1a_n\), since \(\log(en/k)\le\log(en)\).

For the upper probability bound use \(M=\lceil A B_R(\rho)\rceil\) with \(A\) large. Choose \(C_1\) large enough that \(M\le n\) in the stated regime for all large \(n\). For all sufficiently small \(\rho\), \(\rho M/a_M\) then exceeds \(4\log C_2/c_2+1\). Split the \(n\) observations into at most \(2n/M\) independent scores of blocks of length at most \(M\). Their sum dominates \(L_n\); the exponential moment from §1 and Chernoff's inequality yield
\[
 \Pr(L_n\ge k)\le \exp(-c_2 k/a_M+ (2n/M)\log C_2)\le e^{-c n/M}.     \tag{4}
\]
For the lower probability bound take a small fixed \(A>0\), and \(M\) the nearest lower positive multiple of three to \(A B_R(\rho)\). For sufficiently small \(\rho\), \(M\) is large and \(b_Aa_M\ge4\rho M\). By increasing \(C_1\) if necessary \(M\le n/4\). Requiring the anchored rich event on all \(J=\lfloor(n-1)/M\rfloor\) blocks gives \(L_n\ge1+J b_Aa_M\ge k\) and has probability at least \(p_A^J\ge e^{-C n/M}\). Thus the first line of (1) holds for all sufficiently small \(\rho\), uniformly. For \(\rho\) bounded away from zero the predicted exponent is comparable to \(n\); monotonicity and (4) at a small fixed positive density give the upper probability bound, and all \(n-1\) increments nonnegative gives the lower.

For the lower tail write \(B_L(k)=k^2/(\log(ek))^{2\theta}\). If \(M\sim A B_L(k)\) for fixed \(A>0\), then \(a_M/k\to2^\theta\sqrt A\) as \(k\to\infty\). This time choose \(A\) large for the upper probability bound, so \(b a_M>k\) for large \(k\). Then \(L_n\le k\) forces no rich block from (3) among \(\lfloor n/M\rfloor\) disjoint \(M\)-observation intervals, a probability at most \(e^{-c n/M}\). For the lower probability bound take \(A\) small so \(R K_1 a_M\le k\), and require all \(\lceil n/M\rceil\) confined descending blocks in the continued walk. The §1 estimate gives probability at least \(p_D^{\lceil n/M\rceil}\ge e^{-C n/M}\). In both constructions \(M\le n/2\) for sufficiently small \(c_1\), uniformly for large \(k\le c_1a_n\): \(B_L\) is eventually increasing and \(B_L(c_1a_n)/n\to2^{2\theta}c_1^2\). Bounded \(k\ge1\) are included by requiring all \(n-1\) increments strictly negative for the lower bound, and testing independent blocks of a fixed length exceeding this bounded threshold with a positive all-increasing probability for the upper bound. This proves (1).

### 3. No Gumbel normalization

With \(Y_n=L_n/a_n\), the moderate-tail assertion follows by taking logarithms in (1); at \(k\) of either form with \(\log x=o(\log n)\), \(\log(en/k)\) and \(\log(ek)\), respectively, are asymptotic to \(\frac12\log n\). In particular all \(Y_n\) are tight by the mean bound, and some two fixed constants \(0<a<b\) satisfy
\[
 \liminf_n\Pr(Y_n\le a)>0,\qquad \liminf_n\Pr(Y_n\ge b)>0.
\]
Use any \(a\) below the lower-tail cutoff and any \(b\) above the upper-tail cutoff in (1). Suppose \((L_n-\mu_n)/\beta_n\) with \(\beta_n>0\) were converging to a nondegenerate Gumbel. Tightness and the two separated positive probabilities force \(\liminf\beta_n/a_n>0\), since otherwise the normalized separation diverges along a subsequence. If \(\beta_n/a_n\to\infty\) along a subsequence, \(L_n/\beta_n\to0\) in probability there, so tightness would force a further subsequence with a constant limit. Hence \(\beta_n\asymp a_n\). Tightness of both variables then forces \(\mu_n/\beta_n=O(1)\). Along a further subsequence this ratio converges to a finite constant, and \(L_n\ge0\) gives a finite lower endpoint to the limit. The Gumbel law has no such endpoint. In fact (1) implies Gaussian-order right tails and reciprocal-Gaussian-order left tails for any subsequential law of \(Y_n\), at its continuity points. This does not claim existence of a unique subsequential law.

### 4. Speed-\(n\) right rate and the shortest repair

In a path of \(m\) increments let \(Q(m,k)\) be the probability of a weakly increasing chain using both endpoint times \(0,m\) and having at least \(k\) links, for \(0\le k\le m\). In particular \(Q(m,0)=\Pr(S_m\ge0)\). Two independent successful anchored blocks concatenate. For each fixed \(t\in[0,1]\), this and \(\lceil t m\rceil+\lceil t j\rceil\ge\lceil t(m+j)\rceil\) give supermultiplicativity of \(Q(m,\lceil tm\rceil)\). Setting \(p=\Pr(X_1\ge0)\in(0,1)\), all increments nonnegative gives \(Q(m,k)\ge p^m\). Thus Fekete gives the exact characterization
\[
 I(t)=\inf_{m\ge1}-\frac1m\log Q(m,\lceil tm\rceil)
     =\lim_{m\to\infty}-\frac1m\log Q(m,\lceil tm\rceil).             \tag{7}
\]
This is finite, nondecreasing, \(I(0)=0\) by the CLT, and \(I(1)=-\log p\). Concatenating groups of \(a j\) and \(b j\) increments and letting \(j\to\infty\) proves the convexity inequality at rational weights \(a/(a+b)\) between any two \(t\)'s. At an irrational weight approximate the argument of \(I\) from above using rational weights and use monotonicity; hence \(I\) is convex, continuous in the interior, and right-continuous at zero since \(I(t)\le t I(1)\).

This anchored rate is also the rate for the **unanchored** score: if \(L_n\ge k+1\), the first and last times of \(k+1\) chosen indices delimit a segment of length \(m\ge k\) that has an anchored \(k\)-link chain. For each such interval its probability is at most \(\exp[-m I(k/m)]\) by (7). By convexity and \(I(0)=0\), \(m I(k/m)\ge n I(k/n)\). There are at most \(n^2\) intervals. Conversely \(Q(n-1,k)\le\Pr(L_n\ge k+1)\). For \(k=\lceil tn\rceil-1\), \(0<t<1\), apply the latter with the stronger requirement \(\lceil(t+\delta)(n-1)\rceil\) links, and let \(\delta\downarrow0\) using interior continuity. Thus
\[
 \lim_{n\to\infty}-n^{-1}\log\Pr(L_n/n\ge t)=I(t)\quad(0<t<1).
\]
It also holds at 0 and 1 directly. For any fixed \(t>0\), \(I(t)>0\) using (4) with a large **fixed** \(M\) and \(h_M=\lceil2\mathbb E L_M\rceil=o(M)\) in place of \(a_M\), since the mean upper \(M^{1/2+o(1)}\) of ABP holds for all centered finite-variance laws. Explicitly, from amplification with threshold \(h_M\) one has \(\mathbb E e^{c L_M/h_M}\le C\) with universal \(c,C\); splitting into \(M\)-observation blocks and choosing \(tM/h_M\) large yields exponential decay in \(n\). Convexity now makes \(I\) strictly increasing (for \(0<s<t\), \(I(t)\ge(t/s)I(s)>I(s)\)). This ensures each neighborhood of an interior point has the bounded-open-interval lower rate obtained by subtracting a strictly smaller exponential tail. At zero use \(L_n/n\to0\) in probability by the ABP mean bound; at 1 use the all-nonnegative event. Closed-set upper bounds follow by bounding with the tail at the minimum of the set's intersection with \([0,1]\), if nonempty. These are precisely the full speed-\(n\) LDP; endpoint continuity at 1 is proved next. Substituting \(k=\lceil tn\rceil\) in (1) gives the claimed small-\(t\) order in the sharp-order classes.

For completeness, write \(d=m-\lceil (1-\varepsilon)m\rceil=\lfloor \varepsilon m\rfloor\). The event defining \(Q(m,m-d)\) is equivalent to the existence of a partition of the increments into at least \(m-d\) consecutive intervals of nonnegative sum. Call an interval a repair if it has any negative increment. Any such interval has length at least \(r+1\) almost surely; this follows from the definition of \(r\) and a finite union for shorter deterministic intervals. The integer \(r\) is finite: take a negative increment in a bounded interval of positive probability followed by sufficiently many positive increments bounded away from zero. All other intervals can be split into individual nonnegative increments. Thus the repair intervals are disjoint, have lengths \(\ell_i\ge r+1\), and satisfy \(\sum_i(\ell_i-1)\le d\), so their number \(h\) is at most \(d/r\) and their total length is at most \(d+d/r\).

For an upper probability bound, choose their distinct start positions in \(\binom m h\) ways. The number of ordered positive length-excess lists with sum at most \(d\) is at most \(2^d\), by the composition count (the empty list is allowed). We may overcount defective positions/lengths; for any genuine disjoint choice the uncovered increments all have to be nonnegative and have probability at most \(p^{m-d-d/r}\). Therefore
\[
 Q(m,m-d)\le 2^d\,p^{m-d-d/r}\sum_{h\le d/r}\binom m h .
\]
For a lower probability bound use \(\lfloor m/(r+1)\rfloor\) fixed disjoint \((r+1)\)-increment intervals. On exactly \(h=\lfloor d/r\rfloor\) of these require a repair (positive probability \(p_R>0\)), and on all other intervals and remainder require every increment nonnegative. The \(h\) special interval positions have disjoint events since they contain a negative increment. Their total probability is
\[
 \binom{\lfloor m/(r+1)\rfloor}{\lfloor d/r\rfloor}
 p_R^{\lfloor d/r\rfloor}\,p^{m-(r+1)\lfloor d/r\rfloor}.
\]
This indeed makes at most \(d\) omissions, since each chosen repair costs \(r\) links. Taking \(m\to\infty\) at fixed sufficiently small \(\varepsilon\), Stirling's formula in both bounds yields the logarithmic gain \(m(\varepsilon/r)\log(1/\varepsilon)+O_X(\varepsilon m)\) over \(m\log p\) in the normalized limit. This proves (2), and also continuity at 1.

A separate consequence of the lower-tail proof: for each fixed integer \(k\ge1\), \(-n^{-1}\log\Pr(L_n\le k)\) has a finite positive limit. Indeed these probabilities are submultiplicative by taking the two subblocks, and the all-negative event gives a finite exponential lower bound. Testing fixed-size all-increasing subblocks with more than \(k\) observations proves positivity. In the sharp-order classes the limiting rate is \(\asymp(\log(ek))^{2\theta}/k^2\) as \(k\to\infty\), by (1).
