# A converse to random-index transfer for iid sums under arbitrary clocks

**Theorem.** Let \(Z_1,Z_2,\ldots\) be iid real-valued random variables, with no moment assumption, and \(S_n=\sum_{i=1}^n Z_i\), \(S_0=0\). Let \(N(t)\) be finite nonnegative integer-valued random indices, possibly depending on the entire sequence of summands, and assume \(N(t)/t\to\lambda\in(0,\infty)\) in probability. Put \(n(t)=\lfloor\lambda t\rfloor\). For any deterministic \(a_t>0\), if either family \(S_{N(t)}/a_t\) or \(S_{n(t)}/a_t\) is tight as \(t\to\infty\), then
\[
             (S_{N(t)}-S_{n(t)})/a_t\longrightarrow0
             \quad\text{in probability}. \tag{1}
\]
In particular \(S_{N(t)}/\sqrt t\) is tight if and only if \(\mathbb EZ_1=0\) and \(\mathbb EZ_1^2<\infty\); then both sums have the same Gaussian limit with variance \(\lambda\mathbb EZ_1^2\).

This answers [Glynn–Whitt (2002), p. 200 after (1.4)](https://web.stanford.edu/~glynn/papers/2002/GWhitt02.pdf#page=2) in the affirmative: their random-sum CLT implies the deterministic-index CLT even without renewal. In fact tightness is enough, the clock need not be adapted or monotone, and (1) does not require regular variation of the scaling. The usual forward random-index transfer under an Anscombe condition and the original authors' renewal converse are prior; the point here is to deduce the needed control directly from tightness at the possibly dependent random index. Targeted searches did not locate this general converse or an exact prior answer to their question. This result concerns **uncentered** normalized sums of the given iid \(Z_i\), as in the named question; it does not claim (1) from tightness after subtracting a general extrinsic deterministic centering.

## 1. Intrinsic fluctuation scale and a window inequality

A constant summand is immediate: for \(Z_i=z\ne0\), tightness at either clock forces \(n(t)=O(a_t)\) since \(N(t)/n(t)\to1\), and \(z(N(t)-n(t))/a_t\to0\). If \(z=0\), both sums vanish. Assume henceforth the law is nonconstant. For all sufficiently large integers \(n\), choose \(b_n>0\) with
\[
 n\,\mathbb E\min\{Z_1^2/b_n^2,1\}=1,\qquad
 m_n=\mathbb E[Z_1\mathbf 1_{\{|Z_1|\le b_n\}}].
 \tag{2}
\]
Such a choice exists by continuity, since the expectation tends to \(\Pr(Z_1\ne0)>0\) as \(b\downarrow0\) and to zero as \(b\to\infty\), and \(b_n\to\infty\). We use
\[
 n\Pr(|Z_1|>b_n)\le1,\qquad
 n\mathbb E[Z_1^2\mathbf 1_{\{|Z_1|\le b_n\}}]\le b_n^2,\qquad
 b_n^2/n=\mathbb E\min(Z_1^2,b_n^2).
 \tag{3}
\]

For \(0<\delta<1/2\), \(h=\lfloor \delta n\rfloor\), and \(u>0\), the union bound for outliers and Kolmogorov's maximal inequality, separately on the forward and reverse blocks from \(n\), give
\[
 \Pr\!\left(\max_{|k-n|\le h}|S_k-S_n-(k-n)m_n|>u b_n\right)
 \le 2(h/n)(1+u^{-2}). \tag{4}
\]
Indeed the event that any of those \(2h\) summands exceeds \(b_n\) in absolute value has probability at most \(2h/n\). On its complement, the difference after removing \((k-n)m_n\) is the partial sum, up to an overall sign on the reverse block, of the independent centered truncated summands. Their variance sum in either block is at most \(h b_n^2/n\); no conditional independence on the no-outlier event is used.

## 2. Tightness at the random clock forces both scale bounds

Write \(n=n(t)\), \(N=N(t)\). Suppose \(S_N/a_t\) is tight. We first prove
\[
                         n|m_n|=O(a_t+b_n). \tag{5}
\]
The event that none of the first \(2n\) summands exceeds \(b_n\) has probability at least \((1-1/n)^{2n}\), bounded below by a fixed \(p_0>0\). The probability that the maximum centered truncated sum through time \(2n\) exceeds \(K b_n\) is at most \(2/K^2\). Choose \(K\) so this is at most \(p_0/4\). Since \(N/n\to1\), for all large \(t\) the intersection of no outlier, this maximal bound, and \(n/2\le N\le2n\) has probability at least \(p_0/2\). There \(|S_N-Nm_n|\le Kb_n\). Tightness provides \(C\) such that \(|S_N|\le C a_t\) fails with probability less than \(p_0/4\) for all large \(t\). The intersection remains of positive probability, hence deterministically \(n|m_n|/2\le C a_t+Kb_n\), proving (5).

Next we prove \(b_n=O(a_t)\). Otherwise pass to times with \(b_n/a_t\to\infty\). On those times, (5) implies \(n|m_n|=O(b_n)\), while \(S_N/b_n\to0\) in probability by tightness. In (4), for each fixed \(\delta>0\) the indices \(N\) and \(n\) differ by at most \(\lfloor\delta n\rfloor\) with probability tending to one. The skipped drift in that window is \(O(\delta b_n)\). Fix a desired fluctuation tolerance at scale \(b_n\), then let \(\delta\downarrow0\) in (4). This gives \((S_N-S_n)/b_n\to0\), thus \(S_n/b_n\to0\) in probability along the selected times.

To rule this out, use an independent copy \(Z'_1\) and set \(D=Z_1-Z'_1\). We have
\[
       \liminf_{n\to\infty} n\,\mathbb E\min(D^2/b_n^2,1)>0. \tag{6}
\]
If \(\mathbb EZ_1^2<\infty\), the ratio of the truncated second moments of \(D\) and \(Z_1\) tends to \(2\,\mathrm{Var}(Z_1)/\mathbb EZ_1^2>0\). If \(\mathbb EZ_1^2=\infty\), choose any finite \(J>0\) with \(\Pr(|Z'_1|\le J)>0\). On \(|Z_1|\ge 2J,\ |Z'_1|\le J\), one has \(|D|\ge|Z_1|/2\); the omitted part \(|Z_1|<2J\) has bounded truncated second moment whereas the denominator in (3) tends to infinity. Independence supplies a fixed positive lower ratio. This proves (6) in both cases.

Let \(\psi(v)=\mathbb E e^{ivD}=|\mathbb E e^{ivZ_1}|^2\in[0,1]\). The elementary bound \(1-\sin x/x\ge c\min(x^2,1)\) on \(\mathbb R\) and (6) imply
\[
 \liminf_n n\int_0^1(1-\psi(s/b_n))\,ds
 =\liminf_n n\,\mathbb E[1-\sin(D/b_n)/(D/b_n)]>0.
\]
Thus there are \(s_n\in[0,1]\) and a constant \(c'>0\) with \(\psi(s_n/b_n)^n\le e^{-c'}\) for all large \(n\). But this is the characteristic function of \((S_n-S'_n)/b_n\) at \(s_n\), and it would tend to \(1\) if \(S_n/b_n\to0\) in probability, also along any subsequence: the error in the integrand is at most \(\min(2, |S_n-S'_n|/b_n)\), independent of \(s_n\). This contradiction proves \(b_n=O(a_t)\). By (5) it also proves \(n|m_n|=O(a_t)\).

## 3. Transfer and the original CLT

With both scale bounds established, apply (4) in a \(\delta n\) window using thresholds at scale \(a_t\) (since \(b_n\le Ca_t\)), and bound the skipped drift by \(O(\delta a_t)\). As before take \(t\to\infty\) and then \(\delta\downarrow0\); this proves (1). If instead one assumes tightness of the deterministic sum, section 2 with the deterministic clock \(N_0(t)=n(t)\) gives both scale bounds, and the same window estimate applies without any hypothesis on the actual clock beyond the ratio limit. 

At \(a_t=\sqrt t\), (3) and \(b_n=O(\sqrt t)\) imply \(\mathbb EZ_1^2<\infty\) by monotone convergence in the cutoff. The ordinary strong law then gives \(S_N/N\to \mathbb EZ_1\) in probability since \(N\to\infty\) in probability; this implication does not require independence of \(N\). Tightness of \(S_N/\sqrt t\) forces \(S_N/t\to0\), so the mean is zero because \(N/t\to\lambda>0\). Conversely mean zero and finite variance give the deterministic iid CLT, and (1) transfers it to the random clock with precisely the same variance. In particular the implication from (1.2) and (1.3) to (1.4) of Glynn–Whitt holds in their full stated generality. \(\square\)
