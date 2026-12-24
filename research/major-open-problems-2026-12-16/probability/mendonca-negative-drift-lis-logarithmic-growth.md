# Negative drift: the exact logarithmic LIS law and the diffusive crossover

Let \(S_j=X_1+\cdots+X_j\), \(S_0=0\), for iid real increments. Let \(L_N\) be the longest weakly increasing subsequence of \(S_0,\dots,S_{N-1}\). The same results hold for strict increase with the sign convention below. Logs are natural.

**The fixed-drift law.** Suppose \(\mathbb E e^{hX_1}<1\) for some \(h>0\), and \(\Pr(X_1\ge0)>0\) (use \(\Pr(X_1>0)>0\) in the strict case). Let \(T_k\) be the first time there is an increasing subsequence of length \(k+1\) starting at time zero. With \(q_k=\Pr(T_k<\infty)\), define \(\gamma=\inf_{k\ge1} k^{-1}\log(1/q_k)\). Then
\[
 0<\gamma<\infty,\qquad
 \frac{L_N}{\log N}\longrightarrow\frac1\gamma
       \quad\text{almost surely and in mean}.                                      \tag{1}
\]
The usual finite negative mean and a finite positive exponential moment imply the assumed strict Laplace inequality for small \(h\). If the specified sign probability is zero, \(L_N=1\) identically. For a biased nearest-neighbor walk with \(p=\Pr(X_1=1)\in(0,1/2)\) in the **strict** case, (1) gives \(1/\gamma=1/\log((1-p)/p)\) by the elementary probability of reaching level \(k\); weak order permits extra repeated heights and need not have this coefficient.

**Uniform crossover.** Let \(\mu_0\) be a nondegenerate centered law with a finite two-sided exponential moment. Write \(\Lambda(u)=\log\int e^{ux}\mu_0(dx)\), \(d\mu_u(x)=e^{ux-\Lambda(u)}\,d\mu_0(x)\), and \(b_u(N)=\mathbb E_uL_N\). Set \(M=\lfloor\theta^{-2}\rfloor\) and \(B=b_0(M)\). Uniformly for \(N\ge1\) and sufficiently small \(\theta>0\),
\[
 \begin{split}
 b_{-\theta}(N)&\asymp b_0(N) &&(N\le M),\\
 b_{-\theta}(N)&\asymp B\log(2+N/M)&&(N\ge M),\\
 \gamma_{-\theta}^{-1}&\asymp B .
 \end{split}                                                                       \tag{2}
\]
Constants may depend on the centered law; the last coefficient is the one in (1). For unit-variance Gaussian increments of drift \(-\mu<0\), the [centered Gaussian mean order](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/main/projects/monotone-subsequences-of-walks/p5a-centered-walks.md) gives \(\gamma_{-\mu}^{-1}\asymp \mu^{-1}(\log(1/\mu))^{3/4}\) as \(\mu\downarrow0\). The arithmetic weak-LIS case covered by that centered theorem has power \(3/2\) instead. These are sharp orders, not values of the multiplicative constant.

**Scope and prior.** [Mendonça, *Records, drift, and the longest increasing subsequence of biased Gaussian random walks*, 2026](https://arxiv.org/pdf/2605.29185v2#page=3), §III.A, explicitly takes \(\Pr(X_1>0)\ge1/2\) and studies the positive/zero-drift Gaussian transition. This is the opposite-side companion, not a claim that the negative-drift problem is one of its posed questions. The prefix restart below is the standard LIS tail argument already used by [Angel–Balka–Peres, (2.4)](https://arxiv.org/pdf/1407.2860#page=11). The new uses are the anchored length exponent and the matching negative-drift crossover; a targeted search did not find these for biased walks. Section 3 gives an exact approximation by maxima of iid slab scores under a two-sided exponential moment, without asserting a Gumbel limit.

## 1. The anchored exponential rate is the global logarithmic coefficient

Take \(q_0=1\). On \(\{T_k<\infty\}\), some witnessing subsequence ends at \(T_k\) (otherwise it would have existed earlier). An independent anchored chain of length \(\ell+1\) from \(S_{T_k}\) concatenates, sharing only this endpoint. Strong Markov at the stopping time \(T_k\) gives \(q_{k+\ell}\ge q_kq_\ell\). Put \(\varrho=\mathbb E e^{hX_1}<1\) and \(p=\Pr(X_1\ge0)\) or \(\Pr(X_1>0)\) as appropriate. A run of \(k\) increments of that sign yields \(q_k\ge p^k\). In the other direction,
\[
 q_k\le\Pr(\exists j\ge k:S_j\ge0)\le \frac{\varrho^k}{1-\varrho}.
\]
Thus Fekete gives \(-k^{-1}\log q_k\to\gamma\in(0,\infty)\), and \(q_k\le e^{-\gamma k}\) for all \(k\).

For every possible first index of a length-\((k+1)\) subsequence, the followed path has the anchored law, so
\[
                         \Pr(L_N\ge k+1)\le Ne^{-\gamma k}.                         \tag{3}
\]
Summing the tail beyond \(\lceil (\log N)/\gamma\rceil\) bounds the mean above by \((\log N)/\gamma+O(1)\). For the almost-sure bound, choose \(\epsilon>0\) and use (3) at level \((\gamma^{-1}+\epsilon)\log N\) on dyadic \(N\), then use monotonicity of \(L_N\) and the ratio of successive dyadic logarithms tending to one.

For the other direction, choose \(C\) so large that \(\varrho^C<p\). With \(m_k=\lceil Ck\rceil\), the cost of requiring \(T_k\le m_k\) is at most \(\varrho^{m_k+1}/(1-\varrho)\le q_k/2\) for large \(k\), since even a late witness must end at some nonnegative \(S_j\). Try this event independently in \(\lfloor N/(m_k+1)\rfloor\) disjoint intervals of \(m_k+1\) positions. Each test depends only on the increments internal to its own interval, by translation invariance. If \(k=\lfloor(\gamma^{-1}-\epsilon)\log N\rfloor\), where \(0<\epsilon<\gamma^{-1}\), \(q_k=\exp[-(\gamma+o(1))k]\) makes the probability that none succeeds at most \(\exp(-N^{c_\epsilon})\) for all large \(N\). This gives the almost-sure and mean lower bounds. The mean limit and the almost-sure limit with a nonnegative variable also give convergence in \(L^1\).

## 2. A uniform tilt comparison and the log number of diffusive blocks

For any increment law and \(n\ge1\), writing \(b=\mathbb E L_n\), the centered-independent prefix argument gives \(\Pr(L_n\ge j\lceil2b\rceil)\le2^{-j}\) for integers \(j\ge1\). Indeed stop at the first prefix reaching \(\lceil2b\rceil\); the LIS of the full block is bounded above by that first prefix score plus the LIS of the suffix, whose fresh increments have the original law and whose available horizon is at most \(n\). Iteration proves the bound. In particular \(\mathbb E \exp(c L_n/b)\le C\) at some absolute \(c>0\).

For a path of \(r\le M\) increments the likelihood of tilt \(-\theta\) against the base is \(R=\exp(-\theta S_r-r\Lambda(-\theta))\). Its \(L^2(\mathbb P_0)\) norm is uniformly bounded, since \(\Lambda(v)=\Lambda''(0)v^2/2+O(|v|^3)\). Apply Cauchy–Schwarz and the preceding exponential moment at \(n=N\le M\), using \(r=N\) even though \(L_N\) uses only the first \(N-1\) increments. This gives the upper short-horizon comparison and also
\[
                           \mathbb E_{-\theta} e^{c L_M/B}\le C_0                  \tag{4}
\]
with a smaller fixed \(c\). For the lower short-horizon comparison \(\Pr_0(L_N\ge b_0(N)/2)\) is bounded below by the second-moment bound and Paley–Zygmund. By Kolmogorov's maximal inequality, the event can additionally require \(\max_{j\le N}|S_j|\le C_1\sqrt N\) for fixed large \(C_1\), still with positive probability. On this smaller event \(R\) is bounded below uniformly. This proves both short-horizon estimates and the tilted positive probability of a high-score, confined block used below.

**Upper bound.** Tile the positions by consecutive half-open blocks of length \(M\), extending the walk beyond the last observation if necessary. Fix a start block \(i\) and \(u\) above a sufficiently large constant. Let \(k=\lfloor\delta u\rfloor\) for a small fixed \(\delta>0\). A chain of score at least \(uB\) whose first position is in block \(i\) and last position is no later than block \(i+k\) is bounded by the sum of those \(k+1\) full local scores. Their internal increments are independent; (4) and \(\delta\log C_0<c/2\) bound the chance by \(C e^{-cu/2}\).

Otherwise use position relative to block \(i\)'s start, and time counted from there. Such a chain requires either a value below \(-d u/\theta\) in the first block, or a value at least \(-d u/\theta\) at some time \(j\ge kM\). Under \(\mathbb P_{-\theta}\), \(e^{-\theta S_j}\) is a submartingale and \(e^{\theta S_j}\) is a supermartingale, with per-step expected factors \(e^{\Lambda(-2\theta)-\Lambda(-\theta)}\) and \(e^{-\Lambda(-\theta)}\), respectively. The two maximal inequalities (the second conditional at \(kM\), followed by an increasing limit of finite horizons) give the bounds
\[
 \exp[-d u+M(\Lambda(-2\theta)-\Lambda(-\theta))],
 \qquad
 \exp[d u-kM\Lambda(-\theta)] .
\]
Since \(M\Lambda(-\theta)\) is uniformly bounded away from zero and \(k\ge\delta u/2\) for large \(u\), choose a small \(d>0\) so that both terms are at most \(C e^{-c'u}\). Union over the start blocks therefore gives
\[
                \Pr_{-\theta}(L_N\ge u B)
           \le \min\{1,C(2+N/M)e^{-c'u}\}.                                           \tag{5}
\]
Enlarging \(C\) extends this to all \(u\ge0\). Integrating proves the required upper bound.

**Lower bound.** Use disjoint stages of \(2M\) consecutive increments, with scored positions in the corresponding half-open time intervals. Put \(H=C_2/\theta\), with \(C_2>8C_1\). Call a stage successful if its first \(M\) increments have sum in \([H,9H/8]\) and its next \(M\) increments, relative to their own start, have range contained in \([-H/8,H/8]\) and score at least \(B/2\) on their first \(M\) positions. The first test has probability bounded below: by the centered CLT the indicated endpoint interval has probability bounded below for all sufficiently small \(\theta\), since \(H/\sqrt M\to C_2\); the endpoint likelihood under \(-\theta\) on that interval is bounded below. For the second test, the lower short-horizon argument applies with confinement up to and including the last step. The two tests use disjoint increments. The success indicators of different stages are also independent, each of probability at least a constant \(p_0\in(0,1)\) uniform in small \(\theta\).

In a successful stage all harvesting heights are in \([7H/8,5H/4]\) relative to its start, and its ending displacement is at least \(7H/8\). The next successful stage, if consecutive, has all its harvesting heights at least \(7H/4>5H/4\) relative to the old start. Thus a run of \(\ell\) successes yields a chain of score at least \(\ell B/2\), for either ordering convention. Among \(K=\lfloor N/(2M)\rfloor\) stages, test disjoint windows of length \(\ell=\lfloor c_0\log(2+K)\rfloor\). For large \(K\), take \(c_0>0\) small so that \(p_0^\ell\ge (2+K)^{-1/2}\); one succeeds with probability bounded below since \(\lfloor K/\ell\rfloor p_0^\ell\to\infty\). For the finitely bounded values of \(K\) with \(N\ge M\), monotonicity and the short comparison at \(M\) suffice. This proves the matching mean lower bound. Taking \(N\to\infty\) at each fixed small \(\theta\) in (1) and (2) proves the stated uniform comparison for \(\gamma_{-\theta}^{-1}\).

## 3. Exact reduction of fixed-drift extremes to iid slab tails

Assume in addition a finite two-sided exponential moment, and take strict descending records of \(S\) that remain strictly above all their later positions. As for the reflected positive-drift renewal construction, after the first such cut the half-open slabs starting at a cut and excluding the next cut are iid. For clarity, test a new strict descending record as a candidate; if a later position ever reaches or exceeds it, wait at that failure until the first strict record below the minimum reached so far and test again. No intervening record can have been permanent: the failure also crosses each one since the failed candidate, and waiting for a new record crosses none. At each attempted record the stopping past factors against its future conditional on strict subsequent descent relative to it, independently of the past. This event has fixed positive probability, by a finite strictly negative step run followed by the Laplace bound on any upward crossing from sufficiently far below. The same factorization holds when searching under the success conditioning from the previous cut, since a future strictly below the current candidate automatically preserves any previously required floor for the reflected path. The finite failure time has an exponential tail (test \(S_j\ge0\) for some \(j\ge n\)); the distance back to the running minimum on failure has an exponential tail by splitting the failure time at a small multiple of that distance and bounding sums of absolute increments. From distance \(x\) above the current minimum the restart wait satisfies \(\Pr(R_x>j)\le e^{hx}\varrho^j\), with \(h\) decreased if needed. The exponential moment on a single failed trial and recovery tends to its subprobability mass, strictly below one, as its exponent decreases to zero. Summing trials proves a finite exponential moment for the first delay and for the iid gaps (conditioning on descent from the previous cut costs a fixed finite factor).

Let \(D\) denote a regeneration gap and \(Y\) the LIS in its corresponding slab, with \(p_k=\Pr(Y\ge k)\). Slabs are in strict *reverse* height order, so a chain uses at most one slab, including the initial and final partial slabs. For every integer threshold, uniformly in \(k\ge1\),
\[
                \Pr(L_N<k)=
                \exp\!\left(-\frac{N}{\mathbb E D}\,p_k\right)+o(1)
                      \qquad(N\to\infty).                                            \tag{6}
\]
Indeed the renewal strong law sandwiches the number of completed slabs and the index of the last partial one between \(\lfloor (1-\epsilon)N/\mathbb E D\rfloor\) and \(\lceil (1+\epsilon)N/\mathbb E D\rceil\) with probability tending to one. The full LIS is at least the maximum of the smaller deterministic number of full slab scores, and at most the maximum of the larger number together with the initial contribution, which is almost surely finite. For any diverging thresholds, these bounds give (6): \((1-p)^m=e^{-mp}+o(1)\) uniformly over \(p\in[0,1]\) as \(m\to\infty\), and the \(1\pm\epsilon\) exponent factors can be removed uniformly as \(\epsilon\downarrow0\). At bounded thresholds, \(p_k>0\) by (1): bounded full slab scores together with the finite initial score would bound every \(L_N\) on the same path. Both terms in (6) thus tend to zero uniformly on each bounded set of thresholds. Applying these checks to subsequences yields the stated uniform error. This gives the extreme-value law on the actual slab-tail scale, without assuming any convergence of successive tail ratios.
