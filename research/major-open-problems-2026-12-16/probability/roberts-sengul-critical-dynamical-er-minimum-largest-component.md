# The smallest largest component over a unit of critical dynamical Erdős–Rényi time

Let \(G_n(t)\) be the stationary dynamical Erdős–Rényi graph with critical edge probability \(1/n\) and rate-one independent edge resampling. Let \(L_n(t)\) be its largest component order. There exist absolute \(0<c<C<\infty\) such that
\[
 \mathbb P\!\left(c\,\frac{n^{2/3}}{(\log n)^{2/3}}
       \le \inf_{0\le t\le1}L_n(t)
       \le C\,\frac{n^{2/3}}{(\log n)^{2/3}}\right)\longrightarrow1.
 \tag{1}
\]
This determines the order asked for in the fourth question of [Roberts–Şengül (2018), pp. 2–3 of the author preprint](https://arxiv.org/pdf/1610.06000#page=2), not a sharp prefactor or centered law. Their leading **maximum** conjecture was solved by [Bhamidi–Budhiraja–Ray arXiv:2612.07606](https://arxiv.org/pdf/2612.07606#page=3), who expressly leave the minimum open; the varying-refresh and inter-size limsup results of [Fernley–Kolesnik–Roberts arXiv:2612.13603](https://arxiv.org/abs/2612.13603) concern large components, not this minimum. The sequential fixed-window static small-maximal-component asymptotic is due to [Pittel (2001), Corollary 2](https://www.sciencedirect.com/science/article/pii/S0095895600920331); our static upper bound in a moving window uses [De Ambroggio, Theorem 1.1](https://arxiv.org/pdf/2406.12451#page=3). The new input for (1) is a uniform **lower** bound for small largest components in the weighted critical completion of a barely subcritical common core.

## 1. The intersection-graph bound

Partition \([0,1]\) into at most \(2n^{1/3}\) intervals of length at most \(n^{-1/3}\). The intersection graph during such an interval of length \(h\) is Erdős–Rényi with independent edge probability \(n^{-1}\exp(-(1-1/n)h)\): the edge is initially open and sees no subsequent refresh to closed in the interval. This probability is at least \(n^{-1}(1-2n^{-1/3})\). If at any time in an interval \(L_n(t)\le k\), the intersection graph also has maximum component at most \(k\). Stochastic monotonicity and De Ambroggio's Theorem 1.1 with the **fixed** window parameter \(\lambda=-2\) give, at \(k=\lfloor c n^{2/3}(\log n)^{-2/3}\rfloor\), a per-interval probability at most \(\exp[-c_1 (n^{2/3}/(k+1))^{3/2}]\). The \(+1\) accounts for the strict inequality in the cited theorem. Take \(c\) small and sum over the intervals to get the first bound of (1). We do not interchange the two limits in Pittel's sequential asymptotic.

## 2. A small-excursion lower bound for weighted core completion

For positive deterministic weights \(x_i\), \(1\le i\le N\le n\), give the unordered pair \(i,j\) an edge independently with probability \(1-\exp(-q x_i x_j)\), and let \(W_{\max}\) be the maximum total weight of a component. Write \(\sigma_k=\sum_i x_i^k\), \(m=\sigma_2\), and \(w=\max_i x_i/m\). Fix \(\eta>0\). Uniformly over deterministic arrays satisfying
\[
 N\le n,\qquad
 |q-m^{-1}|\le n^{-\eta},\qquad
 |\sigma_3/m^3-1|\le n^{-\eta},\qquad
 m+w\le n^{-\eta},
 \tag{2}
\]
for any fixed \(K>0\), with \(a=K(\log n)^{-2/3}\), we prove
\[
                         \mathbb P(W_{\max}\le a)
                              \ \ge\ \exp(-C_0 a^{-3/2})
 \tag{3}
\]
for all sufficiently large \(n\). The constant \(C_0\) can be taken absolute; the starting \(n\) may depend on \(K,\eta\).

Use [Limic's simultaneous breadth-first walk, Proposition 1](https://arxiv.org/pdf/1812.04436#page=28), in the fixed-\(q\) form recalled in [Bhamidi–Budhiraja–Ray, §4.1](https://arxiv.org/pdf/2612.07606#page=11). Let \(\xi_i\) be independent exponentials of rates \(q x_i\) and set
\[
 X(t)=m^{-1}\left(\sum_i x_i\,{\bf1}_{\{\xi_i\le t\}}-t\right),
 \qquad S_k(t)=\sum_{\xi_i>t}x_i^k .
\]
The excursions of \(X\) above its running minimum have lengths equal in law to the component weights. Write \(d(t)=(qS_2(t)-1)/m\) for the predictable drift, changing \(S_2\) to its left limit at jumps. It decreases with \(t\). Over a block beginning at time \(t\),
\[
 X(t+u)-X(t)=M_t(u)+\int_0^u d(t+v)\,dv ,
 \qquad
 \langle M_t\rangle_u=m^{-2}q\int_0^u S_3(t+v)\,dv.
 \tag{4}
\]
Here \(M_t\) is the compensated one-jump counting martingale, conditional on the clock histories up to \(t\); all its jumps are bounded by \(w\).

Let \(h=a/4\) and let \(T_0\) be \(\sqrt{K_0\log n/a}\) rounded up to a multiple of \(h\), with \(K_0\) a sufficiently large absolute constant fixed below. On \([0,T_0+h]\), except on an event of probability \(\exp(-n^{c_\eta})\), the following estimates hold uniformly:
\[
         |d(t)+t|\le (t+1)/10,\qquad qS_3(t)/m^2=1+o(1).
 \tag{5}
\]
For the first one, independence of the clocks gives
\[
 \mathbb E d(t)=q-m^{-1}-(q^2\sigma_3/m)t+O((q^3\sigma_4/m)t^2),
\]
where \(q^2\sigma_3/m=1+O(n^{-\eta})\) and \(q^3\sigma_4/m=O(w)\). The variance of \(d(t)\) is at most \((q/m)^2 qt\,\sigma_5\le C t w^2\), and its independent summands have ranges at most \(Cw^2\). Bernstein's inequality on a polynomial mesh of \(t\)'s gives the bound with error, say, \(1/20\); monotonicity interpolates between mesh points. For the second estimate, \(q\sigma_3/m^2=1+O(n^{-\eta})\), the nonnegative loss \(q(\sigma_3-S_3(T_0+h))/m^2\) has mean \(O((T_0+h)w)\) and independent summands bounded by \(Cw^3\). Another Bernstein bound with a tolerance \(n^{-c\eta}\) gives (5) at all earlier times as well. The interval length here is only polylogarithmic in \(n\).

We now force a genuine running-minimum record in each block \([jh,(j+1)h]\) through the one beginning at \(T_0\). Fix a sufficiently large constant \(A\). For a block beginning at \(t\) with \(t\sqrt h<A\), require
\[
              \sup_{0\le u\le h}|M_t(u)+8u/\sqrt h|<\sqrt h .
 \tag{6}
\]
Conditional on the clock history at \(t\) whenever the moment bounds in (5) hold there, (6) has probability at least an absolute \(p_*>0\) for all large \(n\), uniformly in the history. In fact the martingales \(M_t(h\cdot)/\sqrt h\) converge to standard Brownian motion on \([0,1]\) uniformly along any such deterministic sequence of remaining weight arrays: their jumps are at most \(w/\sqrt h=o(1)\), and their quadratic variation divided by \(h\) converges in probability uniformly to the identity, by (4). For the latter, conditional on the remaining weights the expected proportion of \(S_3(t)\) removed during the block is at most \(q h\max x_i=O(hw)\); monotonicity and Markov's inequality give the needed uniform assertion. The martingale functional CLT therefore applies, and the Brownian uniform tube of radius 1 about the line of slope \(-8\) has positive probability. If uniformity failed a sequence of violating arrays would contradict that same CLT. Because \(d\le1\) on the good history and is nonincreasing, on (6) the terminal drop is at least \(6\sqrt h\), and the terminal value lies within \(2\sqrt h\) of the smallest value in its own block: for \(v\le u\), the deterministic negative line bounds \(X(t+u)-X(t+v)\) above by \(2\sqrt h\).

For a block beginning at \(t\sqrt h\ge A\), require instead
\[
                    \sup_{0\le u\le h}|M_t(u)| < t h/20 .
 \tag{7}
\]
Conditional on the good moment bounds at its start, the drift is at most \(-t/2\) for the entire block. Its terminal drop on (7) is at least \(9th/20\), and the terminal value is within \(2th/20\) of the block's own infimum. Freedman's inequality for the two signs of the compensated counting martingale gives conditional failure probability at most \(2\exp(-c_2 t^2 h)\), using \(\langle M_t\rangle_h\le C h\) and \(w t=o(1)\) throughout this polylogarithmic horizon. Take \(A\) large so this failure probability is at most \(1/2\), and so the initial late-block drop comfortably exceeds the upper bound \(2\sqrt h\) from a preceding early block.

Starting with \(X(0)=0\), inductively the preceding block's infimum equals the global infimum up to its ending point, and the endpoint is close to that infimum by the bound just proved. The next block drops strictly farther than this preceding gap (whether it is early, late, or the first late block). Thus before its endpoint a new strict running minimum is reached. On the favorable blocks every completed excursion before the last such record has length at most \(2h\), since between any consecutive blocks there is at most \(2h\) between their record points.

For the conditional product bound we only test (5) at the start of each block; declare artificial success at a bad start to keep the stated lower bound for the next conditional success. Early blocks number \(O(h^{-3/2})\); late blocks have failure probabilities whose sum is at most \(C\sum_{j\ge0}\exp(-c_2 j^2 h^3)=O(h^{-3/2})\), and individual probabilities at most \(1/2\). Iterating conditional probabilities therefore gives probability at least \(\exp(-C_3 h^{-3/2})\) for all successes. Subtract the exceptional probability from (5), which is negligible on this scale. This use of a global high-probability estimate does not condition (6) or (7) on future good moments.

Let \(\zeta\) be the first record time after \(T_0\), using first hit of the pre-\(T_0\) running minimum (or \(T_0\) if already at it). On the good block event it is at most \(T_0+h\), all excursions before \(\zeta\) have length at most \(2h\), and \(qS_2(\zeta)\le1-mT_0/2\). It is a stopping time at zero reflected height; no jump occurs at a downward hit. The conjunction of these statements up to \(\zeta\), also imposing \(qS_3(\zeta)\le C m^2\), is measurable at \(\zeta\) and contains the good block event. Thus we do not condition the future tail on the last block's whole outcome.

At \(\zeta\) the remaining exponential clocks are conditionally independent and memoryless. The future excursions have the component-weight law of their remaining weighted graph. Explore a component of this graph from weight \(v_i\), dominated by the multitype branching process with a parent of weight \(v\) having independent Poisson offspring of each remaining type \(j\) with means \(q v x_j\). The active-mass increment then has exponential transform
\(\exp[v(q\sum_{\text{remaining }j}x_j(e^{\theta x_j}-1)-\theta)]\).
Take \(\theta=c_3 T_0/m\) with \(c_3>0\) small. Using \(\theta\max x_i=o(1)\), the deficit \(1-qS_2(\zeta)\ge mT_0/2\), and the upper bound on \(qS_3(\zeta)\), the bracket is at most \(-c_4 T_0^2\). The exponential of \(\theta\) times the active mass plus \(c_4T_0^2\) times the processed mass is therefore a supermartingale. Stop at exhaustion or first processed mass at least \(a\); it bounds the branching-process mass tail by \(\exp(\theta v_i-c_4T_0^2 a)\). The same bound holds for the graph component. Since \(N\le n\) and \(\sup_i\theta v_i=o(1)\), choose \(K_0\) such that the conditional probability of any future component of weight at least \(a\) is at most \(2n\exp(-c_4 K_0\log n)=o(1)\). Combining this **conditional** success with the preceding record-block event proves (3), increasing \(C_0\) if necessary.

## 3. Monitored steps in the dynamical graph

Take step length \(b_n=n^{-1/4}\) and refresh probability \(\epsilon_n=1-e^{-b_n}\). Use the [Lubetzky–Peled common-core decomposition and moment lemma, as formulated in Bhamidi–Budhiraja–Ray §3.1, Lemma 3.1](https://arxiv.org/pdf/2612.07606#page=9). For consecutive monitored graphs their pair law is given by independent sprinklings of edge probability \(p_1=\epsilon_n/n\) on the common \(H\sim G(n,p_0)\), \(p_0=(1-\epsilon_n)/(n(1-\epsilon_n/n))\). Given \(H\), the later graph's rescaled component sizes have the law of \(W(x(H),q)\), where \(x_i(H)=n^{-2/3}|C_i(H)|\) and \(q=-n^{4/3}\log(1-p_1)\). The sprinkling that generates the later graph remains independent given the earlier graph and \(H\). On a deterministic typical set of cores of probability \(1-o(1)\), the three bounds in their Lemma 3.1 give \(q-\sigma_2^{-1}=O((\epsilon_n^3 n)^{-1/15})\), \(\sigma_3/\sigma_2^3-1=O((\epsilon_n^3 n)^{-1/5})\), and \(w=O((\epsilon_n^3 n)^{-1/3}\log(\epsilon_n^3 n))\). Here \(\epsilon_n^3 n\asymp n^{1/4}\) and \(q\asymp n^{1/12}\), so all conditions (2) hold with some fixed \(\eta>0\).

Call an earlier state good if its conditional probability of a typical common core is at least \(1/2\). Its stationary good probability tends to one by the marginal typical-core bound. By (3), from every good earlier state the conditional probability of a later largest component of size at most \(a n^{2/3}\), with \(a=K(\log n)^{-2/3}\), is at least \(p_n=\tfrac12\exp(-C_0 a^{-3/2})\). We need no decorrelation of pairs of rare-event indicators. Among \(m_n=\lfloor n^{1/4}\rfloor\) stationary monitored starts the expected number of bad starts is \(o(m_n)\), so at least \(m_n/2\) are good with probability \(1-o(1)\). The probability of no success over \(m_n/2\) adapted good starts is at most \((1-p_n)^{m_n/2}\): the indicator of no success so far, multiplied by \((1-p_n)^{-j}\) when \(j\) good starts have been used, is a nonnegative supermartingale under the monitored filtration. Take \(K\) large enough that \(C_0 K^{-3/2}<1/4\). Then \(m_n p_n\to\infty\), proving the second bound of (1).

**Scope.** The conclusion is the two-sided order in probability for the literal 2018 minimum question. It claims neither the exact multiplicative constant for the minimum nor a result for the distribution of its minimizing time. The static sharp sequential left tail and the dynamical sharp right-hand maximum were already known and are separate.