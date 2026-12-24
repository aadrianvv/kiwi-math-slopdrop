# Stationary cover time for equal-mass rank-one multipartite chains

17 December 2026. Companion to the rank-one bipartite theorem, with all sizes and any number of parts, in a symmetric quotient model. Neither result treats arbitrary reversible chains.

**Theorem.** Let \(V=\bigsqcup_{i=1}^k V_i\) with \(k\ge2\), \(n_i=|V_i|\ge1\), \(n=\sum_i n_i\). Give each vertex a positive factor \(a_x\), with equal part masses \(\sum_{x\in V_i} a_x\) independent of \(i\). Off the diagonal set \(w_{xy}=a_xa_y\) for vertices in different parts and \(w_{xy}=0\) otherwise. Add arbitrary nonnegative holding weights \(s_x=w_{xx}\). For the stationary discrete-time walk, with time zero counted toward coverage,
\[
                         \mathbb E_\pi C\ge (n-1)H_{n-1}.
\]
Equality holds only when all parts are singleton and there are no holding weights, giving the loopless uniform complete graph. In the loopless case the difference is at least
\[
                 \frac1k-\frac1n+\frac{k}{n}\sum_i(n_i-n/k)^2.
\]
For \(k=2\) the equal-mass stipulation loses no bipartite rank-one chains: the two factor lists can be scaled independently, changing all cross conductances by one common factor, or normalized by reciprocal scaling to have equal total without changing any cross weight.

## 1. Coupon reduction and the last-target comparison

Normalize the common part mass to one, first with zero holds. The visited part process is the uniform loopless walk on \(K_k\), independent of the iid coupon streams in the individual parts, with the current part using its next stream draw. In stationarity the first part is uniform and the initial label is its first draw. Fixing the entire part timeline to a given time, coverage probabilities are products of the within-part coupon coverage probabilities. Averaging two weights in a part maximizes the conditional chance of seeing both, and iterating proves that uniform coupon weights in every part can only decrease cover time stochastically, as in §1 of the bipartite proof. The argument also applies to all target parts other than the initial part if the initial vertex is deterministic.

Here is a comparison for a uniform \(j\)-set \(S\) of targets independent of all streams and the timeline. For every pair \(i,\ell\) with \(n_i\le n_\ell\),
\[
          \Pr(\text{last target of }S\text{ is in }V_i)
          \ \le\ \Pr(\text{last target of }S\text{ is in }V_\ell). \tag{1}
\]
More generally, if the initial part is fixed to be \(h\) and targets come only from other parts, (1) holds for \(i,\ell\ne h\). For either claim the part timeline has the needed \(i,\ell\) transposition symmetry.

Indeed, enlarge \(V_i\) to \(n_\ell\) labels, keeping exactly the same law for the part timeline, not changing its transitions with label counts. Condition on the entire set of chosen target labels outside \(V_i\cup V_\ell\); this fixes the number \(u\) of targets to choose in the two compared parts. In the enlarged system, for a given count \(v\) of \(V_\ell\)-targets the conditional difference \(D(v)=\Pr(\text{last in }V_\ell)-\Pr(\text{last in }V_i)\) is nondecreasing in \(v\). To see this, choose nested lists of \(V_\ell\)-targets and \(V_i\)-targets with sizes \(v\) and \(u-v\), independent of streams; all outside targets stay fixed. Increasing \(v\) can only delay the last first hit in \(V_\ell\) and speed up the last first hit in \(V_i\), while outside first-hit times are unaffected. Empty target-list maxima are set to \(-\infty\); if \(u=0\) the difference is zero. The two parts in the enlarged system have identical coupon count and the timeline exchanges them in distribution. Thus when the \(u\) targets are chosen uniformly among both enlarged parts, the expectation of \(D(v)\) is zero, even conditional on the fixed outside target labels.

Instead draw those \(u\) targets from the original labels, still running the enlarged system. A uniform permutation of the enlarged two-part label pool and its restriction after deleting only extra \(V_i\)-labels couple the two target sets; restriction can only increase \(v\). Thus the difference is nonnegative. Finally restrict the \(V_i\)-stream by erasing all draws of deleted labels (the retained stream is iid uniform on \(V_i\) and independent of the others and the unchanged timeline). Each retained \(V_i\)-target's first-hit index in its stream weakly decreases, hence so does its time in the fixed timeline. Other times do not change. The difference of probabilities cannot decrease. Averaging the outside conditioning proves (1).

In stationarity the resulting probability vector of the last target's part is ordered as the sizes \(n_i\). Thus the expected size of its part is at least \(n/k\), by summing \((n_i-n_\ell)(p_i-p_\ell)\ge0\) over all ordered pairs \(i,\ell\). With fixed initial part \(h\), and sampling only among the \(N=n-n_h\) vertices elsewhere, the same argument gives \(N/(k-1)\).

## 2. Mean cover in stationarity

For uniform within-part coupons, the expected hitting time to a particular vertex in a part of size \(r\), starting from another part, is
\((k-1)+k(r-1)=kr-1\). Indeed the first visit to the target part takes mean \(k-1\), each return mean \(k\), and the number of part visits to draw that label is independent geometric of mean \(r\). From a distinct vertex of the target part, the mean is \(kr\). If the target is fixed and the start stationary, the mean is \(kr-2+1/k\): start in another part with probability \((k-1)/k\), and in its own part a fraction \(1/r\) of starts are already at the target.

Use the exact random-permutation stopping-time calculation of §3 of the bipartite proof. For each \(j\ge2\), adding the \(j\)-th target increases expected cover by at least \(j^{-1}\mathbb E[k|\operatorname{part}(L_j)|-1]\), where \(L_j\) is the last visited of the uniform \(j\)-set. This is at least \((n-1)/j\) by (1). The initial uniform single target contributes \((k/n)\sum_i n_i^2-2+1/k\), not zero. Summing \(j=2,\ldots,n\) yields exactly the surplus in the theorem. Balanced singleton parts have the equality coupon-collector value. Any other number of parts has \(k<n\), so the surplus is positive. The uniformization in §1 transfers the inequality to arbitrary positive factors within the equal-mass parts.

## 3. The arbitrary-start half-bound and holding lift

The case \(k=2\) is already covered by the bipartite proof. Suppose \(k\ge3\). Start from any fixed vertex in part \(h\) of size \(s\), and put \(N=n-s\), \(m=s-1\) (so \(N\ge k-1\), \(m+N=n-1\)). To cover all other parts, lower bound by their uniformized independent coupons with the initial part fixed, as permitted in §1, and apply (1) within those parts. The random-order increments are at least \((kN/(k-1)-1)/j\) for \(j=2,\ldots,N\). A single initial uniform target in those parts has mean at least the same coefficient, by the other-part hitting formula and Cauchy–Schwarz on the \(k-1\) part sizes. Thus
\[
   \mathbb E_x C^0\ \ge\ \left(\frac{kN}{k-1}-1\right)H_N .
\]
Separately, to see all \(m\) other labels of the start part, ignore draws of the initial label in the subsequent coupon sequence there. The retained sequence needs at least \(mH_m\) draws in expectation by uniform coupon minimization. Every subsequent original draw uses one mean-\(k\) intervisit time, independent of the coupons, so \(\mathbb E_x C^0\ge kmH_m\). Set \(H_0=0\).

For clarity these two bounds always give at least \(M/2\), where \(M=(n-1)H_{n-1}\). Write \(T=n-1\), \(f(u)=uH_u\) on nonnegative integers. Their convex combination with weights \(1/k,(k-1)/k\) is at least \(f(m)+f(N)-H_T\). The forward differences \(f(u+1)-f(u)=H_u+1\) are increasing, so \(f(m)+f(N)\ge f(\lfloor T/2\rfloor)+f(\lceil T/2\rceil)\). For \(T\ge7\), \(H_T-H_{\lfloor T/2\rfloor}\le 1\) and \(H_{\lfloor T/2\rfloor}\ge11/6\), hence \(H_{\lfloor T/2\rfloor}/H_T\ge11/17>1/2+1/T\). It follows that the convex combination exceeds \(M/2\). For \(T=5,6\) the balanced sums satisfy respectively \(f(2)+f(3)=17/2>(7/2)H_5\) and \(2f(3)=11>4H_6\). For \(n=3,4,5\): if \(s=1\), the other-part bound is at least \(NH_N=M\) since \(k-1\le N\); if \(n=4,s=2\) the start-part bound is at least \(3> M/2\); if \(n=5,s=2\) the other-part bound is at least \(3H_3>M/2\); and if \(n=5,s=3\) the start-part bound is at least \(6H_2>M/2\). These are all cases with \(k\ge3\).

Now apply the reversible occupation-time identity of §4 of the bipartite proof (also [Goel, Lemma 2.2(2b)](https://hexagonmath.org/pdf/2612.00837v1#page=8)): a loopless stationary bound at \(M\) and all-start bound at \(M/2\) imply the same stationary bound after adding arbitrary nonnegative holding weights. For \(k<n\), strictness follows from the strictly positive loopless stationary surplus. For \(k=n\), identical loopless starting means equal \(M\), so nonzero holdings give a strictly larger mixed term than the lift needs, hence a strict bound.

## Prior and scope

This is a scoped case of [Aldous–Fill, Open Problem 6.30 (1994), §6.6](https://www.stat.berkeley.edu/~aldous/RWG/Book_Ralph/Ch6.S6.html). The equal-size unweighted multipartite cases are arc-transitive, covered by [their Chapter 7 §7.2](https://stat-www.berkeley.edu/pub/users/aldous/RWG/Book_Ralph/Ch7.S2.html); arbitrary sizes or product weights generally destroy that symmetry. [Goel's rank-one clique theorem, Theorem 1.6](https://hexagonmath.org/pdf/2612.00837v1#page=5) assumes all off-diagonal edges are present. The new argument here is a comparison of last-visit part probabilities under label deletion while preserving the symmetric quotient timeline. It does not apply as written to arbitrary unequal part masses when \(k\ge3\): the quotient timeline then no longer has the pair-transposition symmetry. No general reversible-chain or arbitrary multipartite-weights conjecture is asserted.
