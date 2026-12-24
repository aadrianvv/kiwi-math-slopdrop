# A compact strictly monotone restriction attains the elliptic stable walk exponent

Let \(X\) be the \(d\)-dimensional elliptic symmetric stable Lévy process with time-one characteristic function \(\exp[-(\xi^\top\Sigma\xi/2)^{\alpha/2}]\), where \(d\ge2,\ 0<\alpha<2,\ \Sigma>0\). Let \(K\) be a closed convex pointed cone of nonempty interior. On a time set \(E\subset[0,1]\), weak order means \(X(t)-X(s)\in K\) for all \(s<t\) in \(E\); strict order means containment in the interior. Let \(\beta=\beta_{\alpha,\Sigma,K}\) be the stable cone-LIS exponent from the [exact stable walk theorem](elliptic-stable-walk-lis-all-index-cone-exponents.md), equivalently the exponent throughout its [domain of attraction](elliptic-stable-cone-lis-domain-of-attraction.md).

**Theorem.** Almost surely every weakly ordered time set has upper box dimension at most \(\beta\), and there exists a compact strictly ordered time set of Hausdorff dimension \(\beta\). Hence the maximal Hausdorff and upper box dimensions both equal \(\beta\), for weak and strict order. The compact set can also be chosen with \(\dim_{\rm H}X(E)=\alpha\beta\), and the same image dimension for every linear functional in the interior of the dual cone. This is a geometric identification and attainment result, not a value or a proposed universal formula for \(\beta\).

**Positioning.** [Balka–Peres Question 1.10](https://arxiv.org/abs/1406.2789) and [Angel–Balka–Máthé–Peres Question 1.8](https://arxiv.org/abs/1504.04789) ask for the Brownian maximal monotone dimension. [Main P5d](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/main/projects/monotone-subsequences-of-walks/p5d-fixed-covariance.md) identifies and attains that Brownian exponent, including cone orders, by a successful-child tree. Here the Lévy paths have jumps. We use the separated deterministic-window estimate from the stable domain-of-attraction proof rather than Brownian continuity or rounding at sampled positions, and spell out the construction which makes every assertion at actual time points, including limiting points. No fixed-index formula for the Brownian question is claimed. Searches found work on dimensions of Lévy images of prescribed sets, but not this stable monotone-time attainment.

## 1. Upper box bound simultaneously for all time sets

Let \(A_n\) be the closed within-cell score of the attraction companion, and \(a_n=\mathbb E A_n(X|_{[0,n]})\). Its equation (1) gives \(a_{2^j}\le C 2^{j\beta}(j+1)^C\). In the dyadic grid of \([0,1]\), assign time-cell witnesses to every cell meeting an ordered set. Almost surely there are no jumps at any dyadic times, so even if a point is only a shared endpoint its value is in the appropriate within-cell closure. For any selections from different cells the times are weakly in order, and a shared time can contribute the same value to both cells. Thus the number of meeting cells is bounded by the score of the rescaled path on \([0,2^j]\), whose law equals that of \(A_{2^j}(X)\) by stable scaling. For every fixed \(\epsilon>0\), the probability this bound exceeds \(2^{j(\beta+\epsilon)}\) is at most \(C(j+1)^C2^{-j\epsilon}\), a summable sequence. Borel–Cantelli and countable \(\epsilon\downarrow0\) prove the upper box inequality simultaneously, since the counting bound was independent of the chosen set.

## 2. Success at every finite depth with a fixed positive probability

Let \(U_n\) be the robust-window count of §2 of the attraction companion, with grid mesh \(1/H_n\), \(H_n\le C(\log(2+n))^C\), and margin 12 required on the **enlarged** windows. Its construction gives \(\mathbb E U_n\ge c a_n/(\log(2+n))^u\) with \(u=2\alpha+1\). Also \(U_n\le A_n\), by taking one actual value from each inner window. The same prefix restart on successive integer cells gives \(\mathbb E A_n^2\le C a_n^2\): stopping at the first integer end at which the cell score reaches \(\lceil2a_n\rceil\), the future cell score is dominated by that on a fresh full horizon by independent increments and translation invariance. A new cell changes the score by at most one and the concatenation upper inequality holds on these cell counts. As usual the restart gives geometric tails, then the second-moment bound. Paley–Zygmund now implies, for constants \(c,c'>0\),
\[
 \Pr\!\left(U_n\ge c\,a_n/(\log(2+n))^u\right)
                         \ge c'(\log(2+n))^{-2u}.                                \tag{2}
\]
Choose a fixed large \(q>0\) so that \(\Pr(\sup_{t\le n}\|X(t)\|>n^q)=O(n^{-2})\), by stable scaling and the tail bound with Lévy's maximal inequality. Intersect the event in (2) with this oscillation requirement. For all sufficiently large \(n\) the resulting event, called suitable at scale \(n\), has probability at least \(c''(\log(2+n))^{-2u}\).

Set \(n_i=n_0+i\) for \(i\ge1\), with large \(n_0\) fixed, \(H_i=H_{n_i}\), and
\[
  k_i=\Big\lfloor c\,a_{n_i}/(\log(2+n_i))^u\Big\rfloor,\qquad
  p_i=\tfrac12 c''(\log(2+n_i))^{-2u}.
\]
Thus suitability has probability at least \(2p_i\), and by (1) of the attraction companion \(k_i\ge2\) for all \(i\) after enlarging \(n_0\). Pick integers
\[
                     J_i=\max\!\left\{1,\
                             \left\lceil p_{i+1}^{-1}
                                           \log\!\big(n_iH_i/p_i\big)\right\rceil\right\},
\]
so \(J_i\) too is polynomial in \(\log(2+n_i)\).

In a parent interval \(I=[a,a+L]\) at generation \(i\), use the normalized path \((n_i/L)^{1/\alpha}(X(a+Lu/n_i)-X(a))\), \(0\le u\le n_i\), with the original law. Use the predetermined grid of inner windows of normalized length \(1/H_i\), with allowable enlarged windows as in the attraction companion. Split each potential inner window into \(J_i\) equal closed subintervals; these are all possible child placements in that window. The physical child length is \(L/(n_i H_i J_i)\). The test at any interval uses only its relative increments; therefore descendant tests on the \(J_i\) subintervals within a window are independent, irrespective of how those tests correlate with the parent's suitability event. The possible placements themselves do not depend on the path. Endpoint values cause no sharing of increments: each restriction subtracts its value at its initial time, uses increments in the corresponding left-open, right-closed interval, and the endpoints are from a countable deterministic family.

For a prescribed finite depth, call an interval successful if it is suitable and at least \(k_i\) of its ordered windows contain a successful child. At the final child level all intervals are accepted. By backward induction, every generation-\(i\) interval has probability at least \(p_i\) of success, uniformly in the remaining depth. Indeed the probability that any one of the at most \(n_iH_i\) candidate windows has no successful child is at most \(n_iH_i(1-p_{i+1})^{J_i}\le p_i\); subtract this from the suitability probability \(2p_i\). This estimate did not condition on the suitability event, or on its optimizing list of windows.

Root success through increasing finite depths is a decreasing sequence of events, all of probability at least \(p_1\). On their intersection, finite branching of the deterministic placements gives an infinite successful tree with exactly \(k_i\) children per vertex at generation \(i\) (or view the finite successful trees as a finitely branching tree of height extensions). Its root-to-leaf intersection set is nonempty compact because all the intervals are closed and nested, and siblings are separated by a positive gap. Almost surely such a set exists on \([0,1]\) by trying independent disjoint deterministic intervals there: the root success probability after rescaling is the same \(p_1>0\) in each and the tests depend only on their own increments.

## 3. Strict order, the Frostman bound and the image dimension

Write \(\ell_0=1\) initially and \(\ell_i=\ell_{i-1}/(n_iH_iJ_i)\) for the common lengths, before rescaling to a successful root subinterval. Two distinct times of the compact set first split into distinct children at some parent. The children lie in different selected windows, so the ordered difference of the actual path values has cone margin at least \(12(\ell_{i-1}/n_i)^{1/\alpha}\). The margin for nonconsecutive windows follows by summing margins between consecutive windows. The robust test holds on closed enlarged windows, so this applies to limit points of the construction even if the Lévy path jumps at such a point. Compactness here requires no extension of values from a dense time subset.

Give equal conditional mass to all children. The mass of a generation-\(i\) interval is \(1/\prod_{j\le i} k_j\). As \(\log k_i=\beta\log n_i+O(\log\log n_i)\), \(\log(n_i H_i J_i)=\log n_i+O(\log\log n_i)\), and \(\log(\ell_i/\ell_{i+1})=o(\log(1/\ell_i))\), each such mass is at most \(C_s\ell_{i+1}^{s}\) for every \(s<\beta\). Here the error sums are \(o(\sum_{j\le i}\log n_j)\) by \(n_j=n_0+j\). An interval of length between \(\ell_{i+1}\) and \(\ell_i\) meets at most three generation-\(i\) intervals: their lengths are all \(\ell_i\) and their interiors are disjoint. Its mass is at most \(3C_s\) times its length to the \(s\)-th power. Frostman therefore gives \(\dim_{\rm H}E\ge\beta\), and the earlier upper box bound gives equality.

For completeness the oscillation condition also controls the image. At a first split in a parent of length \(L=\ell_{i-1}\), the two inner windows are in different unit cells of the normalized grid and their enlarged versions lie in their own cell interiors. Therefore \(t-s\ge 2L/(n_iH_i)\). The path displacement is at most \(2n_i^q(L/n_i)^{1/\alpha}\), while the margin is at least \(12(L/n_i)^{1/\alpha}\) and \(t-s\le L\). Since every fixed power of \(n_iH_i\) is eventually smaller than \(L^{-\epsilon}\) for every \(\epsilon>0\), these imply, for \(s<t\) in the set and each sufficiently small \(\epsilon>0\),
\[
 c_\epsilon (t-s)^{1/\alpha+\epsilon}
       \le\operatorname{dist}(X(t)-X(s),K^c)
       \le \|X(t)-X(s)\|
       \le C_\epsilon(t-s)^{1/\alpha-\epsilon}.
\]
Constants absorb the finitely many early levels and the successful root interval's scale. Hence the restriction is continuous and injective; the map and its inverse are Hölder on the relevant compact sets, with exponents approaching \(1/\alpha\) and \(\alpha\), respectively. The Hausdorff dimension inequalities in the two directions and \(\epsilon\downarrow0\) give \(\dim_{\rm H}X(E)=\alpha\beta\). For any fixed linear functional interior to the dual, its value on \(K\) dominates a positive multiple of the Euclidean norm and is bounded above by a finite multiple; it inherits both inequalities and the same dimension conclusion. These deterministic inequalities hold on this one set for all such functionals.
