# First-order optimal success for a growing number of best secretaries

Research manuscript, 18 December 2026. Independently checked within the project; not externally refereed. It addresses the growing-target question of Bruss–Louchard using the exact finite model of Vanderbei. The proportional and sparse cases use the same uniform truncation estimate.

## 1. Statement and prior scope

A uniformly random permutation of n uniquely ranked items is shown sequentially. Only relative ranks are visible. Acceptances are irrevocable, and the payoff is 1 exactly when one selects all and only the k globally best items. Write \(v_{n,k}\) for the optimal win probability, \(b=\min(k,n-k)\), and \(p=b/n\). There is an explicitly characterizable continuous positive function \(c:[0,1/2]\to(0,1]\) such that, for **every** sequence with \(b\to\infty\),
\[
 b\,v_{n,k}-c(b/n)\longrightarrow0. \tag{1}
\]
For \(0<p\le1/2\), \(c(p)\) is computed by a limit of finite-horizon backward recursions with a uniform error \(O((pM)^{-1/2})\) at horizon M. At \(p=0\) it is computed by a one-variable controlled pure-birth equation, with \(O(T^{-1/2})\) at the large horizon T and a separately controlled entrance approximation. In particular \(c(1/2)=1\) and \(1/e\le c(0)\le1\). We make no claim of a closed elementary value for \(c(0)\) or of asymptotic individual thresholds.

The literal [Bruss–Louchard, DMTCS 18(3), 2016, §6 Problem 2](https://dmtcs.episciences.org/articles/2185/download#page=12) asks whether their procedure can be extended to κ depending on n. This is the new first-order optimal-value answer for growing κ (and its dual growing complement), not a new finite-time threshold construction. [Vanderbei, MOR 5 (1980), §§2,4–6](https://vanderbei.princeton.edu/tex/myPapers/OptimalChoice_OCR.pdf) already gives the controlled count recursion (2.1)/(4.1), the one-threshold-per-count strategy (Theorem 5.1; structurally answers Bruss–Louchard's Problem 1), and the fixed-k ODE (5.3). In particular the exact central case \(v_{2k,k}=1/(k+1)\) and his central diffusion for interval payoffs are prior. His simple cutoff strategy also gives the lower constant \(1/e\) on our sparse scale. The new point is a uniform *local probability* estimate that connects both growing regimes and determines all their leading coefficients. Searches for growing-k optimal exact-subset asymptotics uncovered fixed small k and related payoff models, not (1); not a priority certificate.

## 2. Controlled Pólya counts and a uniform late-control cutoff

As in Vanderbei, one may restrict to admissible strategies whose accepted items after i observations are exactly the best \(A_i\) of those i items. A rejected item already better than any accepted one renders any eventual success impossible; thus for \(A_i=a\), a newly visible relative rank ≤a is compulsory, rank \(a+1\) is marginal, and a larger rank must be rejected. A marginal decision chooses acceptance with probability \(u\in[0,1]\). Relative ranks at successive arrivals are independent, the next being uniform on \(1,\dots,i+1\); hence the controlled increment has probability
\[
 P(A_{i+1}=a+1\mid\text{current history})=(a+u)/(i+1). \tag{2}
\]
One may let the admissible count exceed k, since that path has terminal payoff zero. This yields the same value as enforcing a cap k and losing once an impossible action is forced. Informationally, the state count is sufficient; the derived bounds also apply to history-dependent controls. Reversing ranks and exchanging accept and reject gives \(v_{n,k}=v_{n,n-k}\). We henceforth take \(k\le n/2\) and \(p=k/n\).

An elementary uniform bound, including for every admissible history-dependent strategy used only through time i, is
\[
 P(A_i=a)\le v_{i,a}\le\frac1{1+\min(a,i-a)}. \tag{3}
\]
For fixed a, \(v_{i,a}\) is nonincreasing in the sample size i: insert a known-worst dummy at an independent uniform position, simulate a strategy for i+1 on the resulting relative ranks, and discard the dummy from the actual acceptance set. The virtual ordering is uniform, real-item relative ranks are unchanged by the worse dummy, and virtual success implies real success. Apply the central exact Vanderbei value at size \(2\min(a,i-a)\) using duality. The two extreme a's are trivial. The argument permits internal randomization; finite optimal values are attained by deterministic controls by dynamic programming.

Define the passive marginal acceptance probability as \((i+1-a)/(i+2)\), so that (2) becomes the Pólya transition \((a+1)/(i+2)\). Under this policy from time zero, \(A_n\) is uniform on \(\{0,\ldots,n\}\); given \(A_n=k\), the accepted positions are uniform among k-subsets by Pólya exchangeability. The passive terminal-success kernel at any state is therefore
\[
 F_{i,a}:=P_{\rm pass}(A_n=k\mid A_i=a)
 =\frac{i+1}{n+1}h_i(a),\qquad
 h_i(a)=P\big(\mathrm{Hypergeom}(n,k,i)=a\big). \tag{4}
\]
It is harmonic for the passive transition. With a general marginal decision, the conditional drift of \(F_{i,A_i}\) is \((u-u_{\rm pass})(F_{i+1,a+1}-F_{i+1,a})/(i+1)\). Let \(v^{[M]}_{n,k}\) be the best win probability using free control through item M and then the passive policy. Telescoping from M to n, and using \(F_{n,a}={\bf1}_{\{a=k\}}\), shows that
\[
 0\le v_{n,k}-v^{[M]}_{n,k}
 \le \sup_{\text{admissible policies}}\sum_{i=M}^{n-1}
 \frac{1}{i+1}\sum_{a=0}^{i}P(A_i=a)\,|F_{i+1,a+1}-F_{i+1,a}|. \tag{5}
\]
Here \(v^{[M]}_{n,k}\) is simply the optimal first-M expectation of \(F_{M,A_M}\).

We now prove, with a universal C and \(pM\ge20\),
\[
 0\le k\big(v_{n,k}-v^{[M]}_{n,k}\big)\le \frac C{\sqrt{pM}}. \tag{6}
\]
Extend each hypergeometric pmf by zero off its support. It is unimodal (adjacent ratios decrease), so its total variation as a sequence is at most twice its maximum. Uniformly for every j,
\[
 \max_a h_j(a) \le \frac{C}{\sqrt{1+p\min(j,n-j)}}. \tag{7}
\]
For (7), condition independent Bin(j,p), Bin(n−j,p) on their sum k. By Stirling, the denominator at the integer mean k is ≥\(c(1+np)^{-1/2}\), and the two binomial maxima are bounded by \(C(1+jp)^{-1/2}\) and \(C(1+(n-j)p)^{-1/2}\), respectively; here \(p\le1/2\). The resulting ratio is (7). Multiplicative upper and lower concentration bounds also hold on the scale \(pj\): the hypergeometric exponential moment is at most \((1-p+pe^\lambda)^j\) for each real λ, by the elementary symmetric mean inequality applied to k copies of \(e^\lambda\) and n−k of 1. Chernoff's method gives \(O(e^{-c pj})\) probability outside any fixed multiplicative neighborhood of pj.

On the bulk \(ip/2\le a\le3ip/2\), inequality (3) bounds each state probability by \(C/(ip)\), since \(p\le1/2\). The sum of \(|h_{i+1}(a+1)-h_{i+1}(a)|\) there is at most \(2\max h_{i+1}\). For a outside this bulk, use only \(P(A_i=a)\le1\); summing the hypergeometric absolute differences there is \(O(e^{-cpi})\), since both a and a+1 are still outside, for instance, the neighborhood \([0.6p(i+1),1.4p(i+1)]\) when \(pi\ge20\). Multiplication by \(k(i+2)/[(i+1)(n+1)]\le2p\) in (5) bounds the normalized contribution at i by
\[
 C\left[\frac{1}{i\sqrt{1+p\min(i+1,n-i-1)}}+p e^{-cpi}\right].
\]
Up to \(i<n/2\) the sum is \(O((pM)^{-1/2})\) by integration. For \(i\ge n/2\) the first term sums to \(O(k^{-1/2})\) by summing \((1+pj)^{-1/2}/n\) over \(0\le j\le n/2\); \(k\ge pM\). The exponential term sums to \(O(e^{-cpM})\). This proves (6), uniformly even at the end of the sampling horizon and as \(p\downarrow0\).

## 3. Proportional targets

Fix \(\theta\in(0,1/2]\). For each fixed M, if \(p\to\theta\), the scaled terminal reward \(kF_{M,a}\) converges uniformly over \(0\le a\le M\) to
\[
 g_{\theta,M}(a)=\theta (M+1){M\choose a}\theta^a(1-\theta)^{M-a}.
\]
Define \(c_M(\theta)\) as the optimal expected reward \(g_{\theta,M}(A_M)\) starting at \(A_0=0\) with transition (2), using a finite backward recursion. Optimization is 1-Lipschitz in the terminal reward's uniform norm, so \(k v^{[M]}_{n,k}\to c_M(\theta)\). These approximants are nondecreasing in M: at finite n enlarging the horizon of free control cannot lower \(v^{[M]}_{n,k}\), and then take the limit for fixed M. They are bounded by 1 using (3). With \(c(\theta)=\lim_M c_M(\theta)\), (6) gives \(0\le c(\theta)-c_M(\theta)\le C/\sqrt{\theta M}\) for \(\theta M\ge20\) (take a slightly larger cutoff if an approximating p is smaller). It also gives \(k v_{n,k}\to c(\theta)\) on every such sequence. The functions \(c_M\) are continuous by finite recursion, hence c is continuous on each compact subinterval of \((0,1/2]\). It is positive: passive play yields ≥\(1/(n+1)\), giving \(c(\theta)\ge\theta\). Vanderbei's exact even central case gives \(c(1/2)=1\).

## 4. Sparse growing targets: the scaled cutoff and the entrance at zero

Suppose \(k\to\infty,\ p=k/n\to0\). Fix \(T\ge 21\) and \(M=\lfloor T/p\rfloor\). Eventually \(M\le n\); (6) approximates \(k v_{n,k}\) by \(k v^{[M]}_{n,k}\) up to \(C/\sqrt T\). The scaled reward \(kF_{M,a}\) converges uniformly over integer \(a\ge0\), extending by zero, to
\[
 g_T(a)=T\,P(\mathrm{Poi}(T)=a).
\]
Indeed \(k(M+1)/(n+1)\to T\), \(M/n\to0\), and a hypergeometric \(H_M\) has \(P(H_M=0)=\prod_{j=0}^{M-1}(1-k/(n-j))\to e^{-T}\) since the sum of the subtracted terms tends to T and the sum of their squares tends to zero. For each fixed a, the adjacent pmf ratios tend to \(T/(a+1)\); consequently the probabilities converge to Poisson in total variation (use the unit mass of the limit to bound the tail).

We describe the limiting finite-horizon optimization of \(g_T\). For \(0<\delta<T\) let \(V_{\delta,T}\) be the best expected \(g_T(A_T)\) for a controlled pure-birth process begun at \(A_\delta=0\), with rate \((a+u)/t\) at time t and state a, \(0\le u\le1\). On \([\delta,T]\) this is nonexplosive by domination by a linear pure-birth process. For calculation, truncate the terminal reward to zero above J and absorb all states above J (counts never decrease). Then the value functions solve the finite backward ODE with terminal values \(g_T\) on \(a\le J\), cemetery value zero, and
\[
 -\partial_t U_a(t)=
 \frac{a[U_{a+1}(t)-U_a(t)]+[U_{a+1}(t)-U_a(t)]_+}{t}. \tag{8}
\]
For the truncated system this follows from one jump stepping, or by verifying the Bellman ODE with the jump generator. The sup error of truncating is at most \(\sup_{a>J}g_T(a)\to0\).

Let \(d=\lfloor\delta/p\rfloor\). If we force rejection through time d, the remaining discrete optimization from \(A_d=0\) converges to \(V_{\delta,T}\). For truncated reward this is the finite Euler convergence of (2) written backwards at \(t=pi\): the increment coefficient \(1/(i+1)=p/[p(i+1)]\) and the drift is exactly the numerator in (8). The drift is uniformly Lipschitz in the finite vector on any fixed \([\delta/2,T+1]\), so ordinary discrete Gronwall proves convergence, with \(p d\to\delta\) and \(pM\to T\). For untruncated rewards use their uniform convergence and small Poisson tail, and the sup-norm bound on changes in optimized value.

There is no need for regularity of the ODE at t=0. If any policy has \(A_d\ge1\), then for every continuation its count at M stochastically dominates the process started at 1 at d and using \(u=0\) from then on (couple the Bernoulli steps by a common uniform since (2) increases in the count and the control). For d≥1 that lower process is the Pólya urn with weights 1 and d at time d and M−d further draws. The probability of zero added acceptances is \(d/M\); its beta-binomial pmf is decreasing, since the ratio at j+1 to j added acceptances is \((M-d-j)/(M-j-1)\le1\). Hence its probability of at most J total accepts is at most \(Jd/M\). With the bounded reward \(kF_{M,a}\) (at most \(T+1\) for large n), the expected reward of any continuation from any such nonzero state is ≤\((T+1)Jd/M +\sup_{a>J}kF_{M,a}\).

If instead \(A_d=0\), the remaining conditional optimized value is the same as the forced-rejection start, because future relative ranks are independent and the count suffices. Thus for fixed T the difference between the unrestricted and the forced-rejection optima is nonnegative and has limsup at most
\[
 (T+1)J\delta/T+\sup_{a>J}g_T(a).
\]
First make the second term small with J large, then the first term small with δ small. The values \(V_{\delta,T}\) increase as \(\delta\downarrow0\) because one can keep \(A_t=0\) until any positive chosen entry time. Let \(L(T)=\lim_{\delta\downarrow0}V_{\delta,T}\). We have proved that \(k v^{[\lfloor T/p\rfloor]}_{n,k}\to L(T)\) along every sparse growing sequence. This proof also bounds the entrance approximation error in (8).

By monotonicity of the amount of free control at finite n, \(L(T)\) is nondecreasing in T, and \(0\le L(T)\le1\) by (3). Define \(c(0)=\lim_{T\to\infty}L(T)\). Inequality (6) gives \(0\le c(0)-L(T)\le C/\sqrt T\) and \(k v_{n,k}\to c(0)\) along all sparse growing sequences. The lower bound \(c(0)\ge1/e\) uses Vanderbei's cutoff strategy: reject the first \(i=\lfloor n/k\rfloor\), then accept all marginal and compulsory candidates. The best of the first i acts as the permanent best rejected candidate, so success occurs exactly when it is overall rank k+1. That event has probability
\[
 \frac{i}{n}\prod_{j=0}^{k-1}\left(1-\frac{i-1}{n-1-j}\right)
 \sim \frac1{e k}
\]
in the sparse growing regime: the sum of the subtracted fractions tends to 1 and their squares sum to zero. Thus \(c(0)\in[1/e,1]\).

Finally \(c(\theta)\to c(0)\) as \(\theta\downarrow0\): for any sequence of positive \(\theta_\ell\downarrow0\), the proportional result allows choosing finite n_\ell and \(k_\ell=\lfloor \theta_\ell n_\ell\rfloor\to\infty\) with \(k_\ell v_{n_\ell,k_\ell}\) within \(1/\ell\) of \(c(\theta_\ell)\); the sparse result then applies. With interior continuity proved already, any sequence \(b/n\in[0,1/2]\) can be treated along converging subsequences to give (1). The continuous function c has a positive minimum, so this also gives the usual multiplicative first-order equivalent.
