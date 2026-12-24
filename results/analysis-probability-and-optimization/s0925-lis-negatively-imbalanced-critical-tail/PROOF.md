# The LIS at a negatively imbalanced critical \(1/x\) tail

Let \(S\) be a real walk with iid increments \(Y\), allowing atoms and ties. Assume
\[
  x\,\Pr(Y>x)\longrightarrow c_+,\qquad
  x\,\Pr(Y<-x)\longrightarrow c_-,\qquad 0<c_+<c_-<\infty .                           \tag{1}
\]
Put \(\kappa=c_--c_+>0\). For \(r>0\) let \(L_N(r)\) be the longest subsequence of \(S_0,\dots,S_{N-1}\) with successive increases at least \(r\); at \(r=0\) use the weak score. The ordinary strict score is between these.

**Theorem.** For the weak score, the strict ordinary score, and every fixed positive margin, with the random limits simultaneous,
\[
 \boxed{\quad
   \lim_{N\to\infty}\frac{\log\mathbb E L_N(r)}{\log N/\log\log N}
    =\lim_{N\to\infty}\frac{\log L_N(r)}{\log N/\log\log N}
    =\log 2\qquad\text{(random limit almost surely).}\quad}                         \tag{2}
\]
This covers in particular the exactly \(1\)-stable laws with unequal tail constants \(c_->c_+>0\), which are not strictly stable without centering. Record counts are much smaller: the expected number of strict ascending records through \(N\) is \((\log N)^{c_+/\kappa+o(1)}\).

**Positioning.** [Mendonça, arXiv:2605.29185v2 §VII](https://arxiv.org/pdf/2605.29185v2#page=8) proposes biased Cauchy as the infinite-variance counterpart to Gaussian drift. A fixed Cauchy location has equal tail constants, a constant drift at every scale, and a positive fixed LIS exponent (see [the large-drift endpoint](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/3354ebe13de0c252aa5e91e571d1fe92b492ba41/research/major-open-problems-2026-12-16/probability/mendonca-cauchy-lis-exponent-large-drift-endpoints.md)). Here the imbalance instead produces a negative drift of order \(\log m\) in \(m\)-step Cauchy normalization. Thus this is a genuinely different, subpolynomial but superpolylogarithmic growth law. This case is outside the [noncentered stable attraction theorem](../../../projects/monotone-subsequences-of-walks/supporting/one-dimensional-stable-domain-of-attraction-lis-exponent.md) with a nondegenerate stable limit. Searches in the earlier heavy-tailed LIS literature and in drifted Cauchy LIS did not locate (2). We do not assume finite means or rely on an exact stable scaling identity. The one-big-jump estimate (5) and the record asymptotic are included for context, not claimed as new: [Berger, Theorem 2.1 and §7.3, equations (7.4)–(7.5)](https://arxiv.org/pdf/1706.07924) establish the corresponding large-deviation and renewal estimates.

## 1. Truncation estimates and the one-big-jump connector

For \(h\) large let \(q_h=\Pr(|Y|>h)\) and \(U\) have law \(Y\) conditional on \(|Y|\le h\). By tail integration under (1),
\[
 q_h=O(1/h),\qquad \mu_h=\mathbb E U\sim-\kappa\log h,\qquad
                         \operatorname{Var}(U)\le C h.                              \tag{3}
\]
Indeed the truncated first moment is the integral of the difference of the two tail functions up to \(h\), minus \(h\) times that difference at \(h\); the latter is bounded. For the second moment use \(\int_0^h 2t\Pr(|Y|>t)\,dt=O(h)\). At each cutoff we may represent the original increments by independent Bernoulli masks \(I_i\) of probability \(q_h\), independent conditional-truncated samples \(U_i\), and independent tail samples \(V_i\) of law \(Y\) given \(|Y|>h\): set \(Y_i=U_i\) if \(I_i=0\), and \(Y_i=V_i\) otherwise. This only couples a single scale; all resulting inequalities hold for the same original walk law.

In particular for a sufficiently large fixed \(H\), an \(m\)-observation block satisfies
\[
     \Pr\big(\max_{j<m}|S_j-S_0|\le Hm\log m\big)\ge 7/8                             \tag{4}
\]
for all sufficiently large \(m\). Cut at \(h=m\log m\). The chance of any mask through \(m\) is \(O(1/\log m)\); the centered truncated increments have total variance \(O(m^2\log m)\), hence their maximum is at most \(m\log m\) except on probability \(O(1/\log m)\) by Doob. The mean drift is \(O(m\log m)\).

For later use the ordinary one-big-jump estimate is, for each fixed \(b\ge0\),
\[
                  \Pr(S_m>b m\log m)\ \sim\
                               \frac{c_+}{(b+\kappa)\log m}.                        \tag{5}
\]
To verify it, cut at \(h=\varepsilon m\log m\) with \(0<\varepsilon<\eta<\kappa/4\). The probability of at least two masks is \(O_\varepsilon((\log m)^{-2})\). By (3) and Chebyshev the truncated sum differs from \(-\kappa m\log m\) by at most \(\eta m\log m\) except on probability \(O(\varepsilon/(\eta^2\log m))\) for large \(m\). On this event the original sum cannot exceed the threshold with zero masks. With exactly one mask, its tail sample must exceed \((b+\kappa-\eta-\varepsilon)m\log m\) for an exceedance to be possible, and a tail sample exceeding \((b+\kappa+\eta+\varepsilon)m\log m\) suffices. For the upper use the union bound on that tail event and the two exceptions. For the lower require the larger increment with no other masks, independently of the good truncated sum. Its probability is \(m\Pr(Y>(b+\kappa+\eta+\varepsilon)m\log m)(1-q_h)^{m-1}\) times a factor tending to one. Multiply by \(\log m\), first let \(\varepsilon\) tend to zero and then \(\eta\) tend to zero. This proves (5), even with lattice ties because all sufficient thresholds were separated strictly.

The exact skew \(1\)-stable cases fit (1): for a Lévy measure \(c_+ x^{-2}dx\) on the positive half-line and \(c_-|x|^{-2}dx\) on the negative one, the jump probabilities on a unit interval above \(x\) on the respective sides are asymptotic to \(c_\pm/x\). To see these are also the marginal tails, split at jump magnitude \(\varepsilon x\). The probability of two such jumps is \(O_\varepsilon(x^{-2})\), the compensated remainder has variance \(O(\varepsilon x)\), and its deterministic drift is \(O(\log x)\). Compare a single jump at \((1\pm\eta)x\) while the remainder is at most \(\eta x\); its exceptional probability is \(O(\varepsilon/(\eta^2 x))\). Sending \(x\), then \(\varepsilon^{-1}\), then \(\eta^{-1}\) to infinity gives the asserted constants on both sides. The unequal first-tail constants yield the logarithmic drift, not a change of tail index.

## 2. Upper recursion on the weak score

Write \(L_N=L_N(0)\). For an integer \(m\) large, set
\[
 M=\kappa\log m,\quad a=(\log M)^{2/3},\quad D=\lceil e^a\rceil,\quad
 B=2D,\quad \delta=e^{-a},\quad h=\delta M m,\quad
                   p_m=\left\lfloor\frac{\log M-3a}{\log 2}\right\rfloor .
\]
These integers \(D=D_m\) and \(p_m\ge1\) are used at that one scale; \(p_m\) is nondecreasing for sufficiently large \(m\). By (3), \(\mu_h\sim -M\) since \(\log h\sim\log m\). The independent masked count \(Q=\sum_{i\le Bm}I_i\) has mean \(Bm q_h=O(B/(\delta M))\). For the centered truncated path \(W_j=\sum_{i\le j}(U_i-\mu_h)\), \(|U_i-\mu_h|\le2h\) and (3) give \(\log \mathbb E\exp(\pm(U_i-\mu_h)/h)\le C/h\). The exponential maximal bound yields
\[
  \Pr(\max_{j\le Bm}|W_j|>Mm/8)
    \le2\exp[-1/(8\delta)+CB/(\delta M)]\le2e^{-c/\delta}.                          \tag{6}
\]
Here \(B/M\to0\). On the good event, two observations in the same interval between consecutive masked increments and separated by at least \(m\) are strictly decreasing: the original walk differs from the truncated walk by a constant there, the truncated drift contributes at most \(-Mm/2\), and the difference of centered fluctuations is at most \(Mm/4\).

Consequently every increasing chain is split by the masks into at most \(Q+1\) portions, each of span \(<m\). Each portion fits in a window of \(2m\) observations starting at a multiple of \(m\) (use the last full window for the last \(m\) positions). Let \(Z\) be the maximum weak score of the truncated path over these at most \(B\) windows. On the good event \(L_{Bm}\le(Q+1)Z\), and \(Q\) is independent of the entire truncated path. For \(p=p_m\), \(\mathbb E(Q+1)^p\le \mathbb E 2^{pQ}\le\exp(Bm q_h 2^p)\), using \((q+1)\le2^q\) for integers \(q\ge0\). Any individual truncated window's \(p\)-moment is at most \((1-q_h)^{-2m}\mathbb E L_{2m}^p\), by the no-mask event for the original walk in that window. Summing over the windows and using \(Bm q_h2^p=O(e^{-a})\) shows
\[
                    \mathbb E[L_{Bm}^p;\mathrm{good}]\le C B\,\mathbb E L_{2m}^p . \tag{7}
\]

The failure contribution can be absorbed **relatively**, not by multiplying (6) by \(Bm\). For any iid walk \(L_k\) has an absolute exponential tail on its mean scale: with \(v=\lceil2\mathbb E L_k\rceil\), stop at the first prefix reaching \(v\), where it reaches \(v\) exactly; the independent suffix after it is dominated by a fresh size-\(k\) score. Markov for the first stop and induction on multiples of \(v\) prove \(\Pr(L_k\ge jv)\le2^{-j}\). Thus \(\|L_k\|_q\le C q\,\mathbb E L_k\) for any \(q\ge1\). Cauchy–Schwarz bounds the contribution to \(\mathbb E L_{Bm}^p\) from failure in (6) by \((Cp)^p\sqrt{\Pr(\mathrm{bad})}\,\mathbb E L_{Bm}^p=o(1)\mathbb E L_{Bm}^p\), uniformly at the designated scales. Absorbing it in (7) gives
\[
                             \mathbb E L_{2D_m m}^{p_m}\le C B\,\mathbb E L_{2m}^{p_m}.          \tag{8}
\]

Now start at a sufficiently large integer \(m_0\) and take exactly \(m_{j+1}=D_{m_j}m_j\); (8) maps \(2m_j\) to \(2m_{j+1}\). At a step of unchanged moment order, its log-norm cost is at most \(\log(C B)/p_{m_j}\). When the integer order increases, additionally use \(\|L_k\|_{p'}\le Cp'\mathbb E L_k\le Cp'\|L_k\|_{p}\) for \(p'>p\). There are at most \(p_{m_j}=O(\log\log m_j)\) changes up to \(m_j\), costing in total \(O(\log\log m_j\log\log\log m_j)\); this factor is not incurred at unchanged orders. Put \(u_j=\log m_j\). As \(j\to\infty\),
\[
 \frac{\log(CB)}{p_{m_j}}
    =(\log 2+o(1))\,\frac{u_{j+1}-u_j}{\log u_j},
 \qquad
 u_{j+1}-u_j=O((\log u_j)^{2/3})=o(u_j).
\]
Thus the sum of step costs is at most \((\log 2+o(1))u_j/\log u_j\): compare to the integral of \(du/\log u\), whose integrand is asymptotically constant over each step and whose integral is asymptotic to \(u/\log u\). The total moment-change cost is negligible on this scale. Monotonicity between the integer horizons \(2m_j\) proves the upper bound in (2) for the mean. For the almost-sure bound, apply Markov on dyadic \(N\) with a positive slack in the coefficient \(\log 2\); the exceptional probabilities are \(e^{-\Omega(\log N/\log\log N)}\), summable along dyadic \(N\). Monotonicity fills the gaps.

## 3. Lower recursion and record comparison

Fix \(r>0\). Starting at a sufficiently large integer \(m\) with \(Hm\log m\ge r\), take a trial consisting of three \(m\)-blocks, using the first and third as children. If each child has probability at least \(1/2\) of attaining a given score, then its simultaneous rich and confined event from (4) has probability at least \(3/8\). The connector from the last position of the first child to the first position of the third has \(m+1\) increments independent of both children. By (5) with a fixed sufficiently large \(b\), it exceeds \(4Hm\log m\) with probability at least \(c/\log m\). On both confinement events this places every third-child value above every first-child value by at least \(Hm\log m\), so the two gap-\(r\) chains concatenate. The child events are intersected by a union bound, not by conditioning on how a fine chain is chosen.

Use exactly \(\lceil A\log m\rceil\) disjoint trials, with \(A\) large enough for a success probability at least \(1/2\) across all trials. Thus as the integer horizon increases by \(m_{j+1}=3\lceil A\log m_j\rceil m_j\), a gap-\(r\) score of \(2^j\) is attained with probability at least \(1/2\). If \(w_j=\log m_j\), then \(w_{j+1}-w_j=\log w_j+O(1)\), giving \(j\sim w_j/\log w_j\) by the same integral comparison. For an arbitrary large \(N\) use the largest such \(m_j\le N/(\log N)^2\); since the next scale ratio is \(O(\log N)\), its horizon is at least \(c N/(\log N)^3\). There are at least \(\lfloor(\log N)^2\rfloor\) independent internal trials of that size, and \(\log m_j\sim\log N\). Failure of all these trials is summable along dyadic \(N\). This proves the matching mean and almost-sure lower bounds. Monotonicity in \(r\) and integer margins give all fixed margins simultaneously and sandwich the strict ordinary score.

For the record comparison, let \(u_m\) be the chance that step \(m\) is a strict ascending record, and \(u_0=1\). The strict Sparre Andersen–Spitzer renewal identity gives \(\sum_{m\ge0} u_m z^m=\exp(\sum_{k\ge1}z^k\Pr(S_k>0)/k)\), also for tied increments with this strict convention. By (5) at \(b=0\), its logarithm is \((c_+/\kappa+o(1))\log\log(1/(1-z))\) as \(z\uparrow1\), by elementary summation of \(1/(k\log k)\) below the exponential cutoff and the bounded tail above it. For the partial sum to \(N\), take \(z=e^{-1/N}\) for the upper estimate. For the lower take \(z=e^{-1/R}\), \(R=N/(\log N)^2\): the terms beyond \(N\) are at most \(\sum_{m>N}e^{-m/R}\) since \(u_m\le1\), and this is negligible. This gives \(\sum_{m\le N}u_m=(\log N)^{c_+/\kappa+o(1)}\), in contrast with (2).

## Reviewed companion from the December campaign

# K1512 — PASS scope, companion to S0925 and existing walk-LIS project  Exact negative location endpoint β(−M)~log2/log M for symmetric unit Cauchy plus linear drift, and positive 1−β(M) of order 1/M only. [Mendonça 2026 §VII](https://arxiv.org/pdf/2605.29185v2#page=8) proposes biased Cauchy, record power known; [Mendonça et al 2019](https://arxiv.org/abs/1907.00486) numerical symmetric heavy tails, 2026 Mendonça–Freire discrete symmetric fits not fixed drift endpoint. Current web and Cinna/AI catalog checks no same extreme parameter rate. Existing R098/R010/P5d cover related regimes; S0925 negative tail imbalance uses different distributional regime, but same campaign's negative-drift mechanism. Preserve as companion rather than count a second closure.  Checked separation of jumps >δMm over Bm into independent Poisson count and bounded-jump compensated process; exponential maximal error uniform in fine length. Within each surviving no-big-jump interval every chain spans <m; bound by (Q+1) largest 2m-window score and use conditional no-big-jump comparison. Uniform exponential score tail via first prefix hitting v=ceil(2 mean), independent continuation; Cauchy–Schwarz absorbs bad term in p-moment itself. Set log D=(log M)^2/3, δ=e^-a, p~log M/log2, iterate E L_(2Dm)^p≤CB E L_(2m)^p yields upper endpoint coefficient. Binary insertion with two rich/confined children and connector tail c/M, A M independent trials doubles median fixed-gap score at parent factor O(M). Positive endpoint uses independent rich blocks and negative connector to force loss c/M of mean, with record lower bound. Existence/common exponents imported from K1611 P5d supporting proof, not a new independent full statement. Bound argument directly controls limsup/liminf mean exponents. No fixed μ LIS leading constant. Attach to S0925 project or P5d as additional theorem, no separate rank. See [mendonca-cauchy-lis-exponent-large-drift-endpoints](supporting/mendonca-cauchy-lis-exponent-large-drift-endpoints.md).
