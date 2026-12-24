# Kurushima–Ano record duration with arbitrary decreasing rank utility

**Status.** Proposed proof, independently checked; not externally refereed. No claim of a new top-two solution. The new scope is the general fixed-horizon, record-only rank-utility extension, in both information models.

## 1. Target and theorem

[A. Kurushima and K. Ano, *A Note on the Generalization of Utility Maximizing Problem in Optimal Stopping*, Sophia Economic Review 58 (2013), pp. 87–93](https://fe.sophia.ac.jp/wp/wp-content/uploads/2024/02/58-09.pdf), §IV p. 93, suggests extending their model to a held record remaining within arbitrary rank \(m\) and to utility based on relative rank. Their Theorems 2–3 treat the top-two problem with acceptance restricted to records. Their [2010 RIMS paper, pp. 50–54](https://www.kurims.kyoto-u.ac.jp/~kyodo/kokyuroku/contents/pdf/1682-07.pdf#page=5) and the [2016 survey, §3.5, Conjecture 1](https://arxiv.org/pdf/1605.08364#page=16) state the full-information top-two threshold question; top two was already stated in the intervening 2013 Theorem 3. The corrected probability-model top-two formula also has a [public August 2026 proof](https://mathdb.com/p/333222/monotonicity-of-the-optimal-stopping-region-for-the-duration), despite that page's unverified label. For the baseline top-one model see [Ferguson, Hardwick and Tamaki (1993)](https://www.tomsferguson.com/papers/duration.pdf). [Szajowski–Tamaki](https://doi.org/10.1016/j.orl.2016.05.002) allow accepting a second-best observation in a different no-information model, not asserted here. Targeted title, citation-chain, and rank-payoff searches found no exact all-ranks theorem for the following fixed-horizon record-only setting. The 2013 source presents the broader model as a direction, not a formally quantified conjecture.

Fix a deterministic number \(N\) of observations with distinct ranks. One may select a single observation only on its arrival and only if it is a new maximum. If an observation is selected at time \(k\), let \(R_t\) be its rank among observations \(1,\ldots,t\), with rank one best, and earn \(\sum_{t=k}^N f(R_t)\). Here \(0\le f(r+1)\le f(r)<\infty\), with \(f\) fixed. Taking \(f(r)=1_{r\le m}\) gives exactly the top-\(m\) shelf life (include the acceptance date, exclude the date the rank leaves top \(m\), and truncate at \(N\)). This interprets rank utility per holding date, not as a utility of the selected object's absolute value. No recall, second-best acceptance, random horizon, or nonmonotone rank utility is asserted. A policy selecting no record earns zero.

**Theorem.** In the full-information model of i.i.d. draws from a known continuous distribution, at a record of quantile \(x\) with \(n\) dates left including today, an optimal policy stops exactly when \(x\ge s_n\); \(s_n\) is nondecreasing in \(n\), and an explicit single binomial sign test determines it. In the no-information model of a uniform permutation, observed only through relative ranks, an optimal policy accepts the first record at or after an explicitly determined date \(k_N\). In both models the one-record-look-ahead condition is exact. For nonconstant \(f\), the full-information thresholds have \(n(1-s_n)\to\theta_f\in(0,\infty)\), a scalar Poisson root. The no-information thresholds have \(k_N/N\to a_f\in(0,1)\), a scalar integral root. For constant \(f\) both rules accept immediately. The identically zero case is included by choosing immediate acceptance; in the proofs assume \(f(1)>0\).

## 2. Full information: a binomial sign test

The probability-integral transform gives independent uniform quantiles and preserves the ranks almost surely. For a current record \(x<1\) set \(q=1-x\). Use \(n-1\) subsequent real samples plus one independent fictitious sample at maturity. Let \(I_j\) indicate that sample \(j\) exceeds \(x\), \(S_j=\sum_{i=1}^j I_i\), and \(B=S_n\), so \(B\sim{\rm Bin}(n,q)\) and \(S_0=0\). If we accept now the expected reward is \(U_n(x)=\mathbb E\sum_{j=0}^{n-1}f(1+S_j)\). Put \(W(0)=0\), \(W(b)=\sum_{r=1}^b f(r)\). Since \(I_j\) is independent of \(S_{j-1}\),
\[
qU_n(x)=\mathbb E\sum_{j=1}^n I_j f(1+S_{j-1})=\mathbb E W(B). \tag{1}
\]
The last equality holds pathwise, since the successive successes visit the ranks in order.

Write \(C_n(x)\) for the expected reward of rejecting now and accepting the next real record, or earning zero if none arrives. Conditional on \(B=b>0\) and the set of success indices, the \(b\) associated values are independent uniforms in \((x,1)\). If \(K\) is the first success index and \(Y\) its value, \(\rho=(1-Y)/q\) is uniform on \((0,1)\) and independent of that index set. Conditional on this \(\rho\), the number \(B'\) of the remaining successes whose values exceed \(Y\) is \({\rm Bin}(b-1,\rho)\); the other positions are below \(x\), hence below \(Y\). If \(K<n\), the new record has \(n-K\) dates left, its future real observations plus the same dummy form its compensated experiment in (1), and these samples are i.i.d. unconditionally given the first index and value. In particular, conditional only on \(K,Y\), the expected reward is \(\mathbb E[W(B')\mid K,Y]/(q\rho)\). Multiplying by \(q\) and taking expectations gives the same result as taking \(\mathbb E[W(B')/\rho]\) in the enlarged experiment. One does not apply the compensation identity separately under the conditioning on \(B\). If \(K=n\), there is no accepted record, \(b=1\), and \(B'=0\), correctly giving zero in this formula also. If \(B=0\), the contribution is zero.

For \(j\ge0\) define \(A(j)=\int_0^1\mathbb E W({\rm Bin}(j,\rho))\,d\rho/\rho\). The integral is finite, since \(W(b)\le f(1)b\). By adding one conditional Bernoulli,
\[
A(j)-A(j-1)=\int_0^1\mathbb E f(1+{\rm Bin}(j-1,\rho))\,d\rho
             =\frac{W(j)}{j}\quad(j\ge1).
\]
Indeed \(\int_0^1\binom{j-1}{i}\rho^i(1-\rho)^{j-1-i}\,d\rho=1/j\) for every \(0\le i<j\), by the beta integral. Consequently the one-record gain \(G_n=U_n-C_n\) satisfies
\[
qG_n(x)=\mathbb E D(B),\qquad
D(0)=0,\quad D(b)=W(b)-\sum_{j=1}^{b-1}\frac{W(j)}{j}\quad(b\ge1). \tag{2}
\]
In particular \(D(1)=f(1)\) and \(D(b+1)-D(b)=f(b+1)-W(b)/b\le0\) for \(b\ge1\).

For \(0<q<1\), the sign in (2) is the sign of the expectation of \(D\) under the binomial law conditioned on \(B>0\). That law increases in the likelihood-ratio order with \(q\) at fixed \(n\), by the increasing odds factor in \(b\), and with \(n\) at fixed \(q\), by the factor \((n+1)(1-q)/(n+1-b)\) on the common positive support and an additional point at its upper end. Normalizing constants do not affect these orders. Expectations of a decreasing \(D\) therefore decrease with \(q\) and \(n\) (for example, use the covariance inequality with the monotone likelihood ratio and account separately for the upper atom). For \(q\to0\) the conditional law tends to the atom at \(1\), and for \(q\to1\) it tends to the atom at \(n\). At \(x=1\) the gain is \(nf(1)>0\). Thus \(s_n=0\) if \(D(n)\ge0\); otherwise \(s_n=1-q_n\), where \(q_n\in(0,1)\) is the unique root of (2). In the latter case the conditional expectation is strictly decreasing with \(q\), because the likelihood ratio is strictly increasing and \(D(1)\ne D(n)\). Values at \(x=0\) are included by continuity (or take \(q=1\) directly in (1)–(2)). The sets \(G_n(x)\ge0\) expand with increasing \(x\) or decreasing \(n\), which proves the threshold monotonicity.

On this set all next-record states also belong to the set: their values are larger and fewer dates remain. Backward induction shows that immediate acceptance is then optimal, since any next-record state has optimal stop payoff and the gain against that continuation is nonnegative. Outside the set, even waiting to the next record and accepting it strictly improves on accepting now. The induction starts at the last date. This proves optimality even among all observed-history policies: given the current record its quantile and the remaining horizon determine the relevant future law and payoff.

For \(f(r)=1_{r\le m}\), (2) specializes, with \(H_k=\sum_{j=1}^k1/j\), to
\[
D(0)=0,\quad D(b)=1\ (1\le b\le m),\quad
D(m+1)=0,\quad D(b)=-m(H_{b-1}-H_m)\ (b\ge m+2). \tag{3}
\]
In particular the threshold is zero for \(n\le m+1\). For \(m=2\) the correct payoff is \(U_n(x)=\sum_{j=0}^{n-1}\Pr({\rm Bin}(j,1-x)\le1)\); neither a nonzero last-stage threshold nor the misindexed simplified formulas printed in the older top-two texts are needed here.

If \(f\) is nonconstant, choose \(r_0\) with \(f(r_0)<f(1)\). For \(b+1\ge r_0\) the decrement in \(D\) is at least \((f(1)-f(r_0))/b\), from the first term of \(W(b)\) alone. Hence \(D(b)\to-\infty\). For \(P_\theta\sim{\rm Poi}(\theta)\), the conditional expectation of \(D(P_\theta)\) given \(P_\theta>0\) is continuous, strictly decreasing by the same likelihood-ratio argument, tends to \(f(1)>0\) at zero, and is negative for all sufficiently large \(\theta\): use \(D(b)<-\epsilon\) beyond a fixed integer and \(D(b)\le f(1)\) for all \(b\ge1\). Continuity follows from locally uniform convergence of the Poisson series, since \(|D(b)|\le f(1)b\). Let \(\theta_f\) be its unique positive root. At \(q=\theta/n\), the expectations in (2) converge to \(\mathbb E D(P_\theta)\), by the binomial-to-Poisson limit and the uniform second-moment bound on \(B\). Taking fixed \(\theta<\theta_f\) and \(\theta>\theta_f\) proves \(n(1-s_n)\to\theta_f\).

## 3. No information: a concave payoff in the record's arrival time

For \(1\le k\le t\le N\), let \(M_{k,t}\) be the minimum of a uniform \(k\)-subset of \(\{1,\ldots,t\}\), and let \(h_t(k)=\mathbb E f(M_{k,t})\). Conditional on any relative history making the \(k\)th arrival a record, the set of ranks within the first \(t\) held by the first \(k\) observations is a uniform \(k\)-subset: their internal order is independent of this subset. The accepted record's rank at date \(t\) is its minimum. Its stop payoff is therefore
\[
U_N(k)=\sum_{t=k}^N h_t(k). \tag{4}
\]

For fixed \(t\), \(h_t(k)\) has nonnegative, nonincreasing first differences in \(k\). To see this write \(f(r)=f_\infty+\sum_{m\ge1} (f(m)-f(m+1))1_{r\le m}\). For a single top-\(m\) indicator, when \(m<t\) the first difference at \(k\) (\(1\le k<t\)) is
\[
\frac{\binom{t-m}{k}}{\binom tk}\frac{m}{t-k}.
\]
This is the probability of missing the best \(m\) in the first \(k\) draws and hitting them at draw \(k+1\); successive positive terms have ratio \((t-m-k)/(t-k-1)\le1\), and the rest vanish. If \(m\ge t\), all these differences are zero. The positive linear combination proves the claim for \(f\). Since \(h_k(k)=f(1)\),
\[
U_N(k+1)-U_N(k)=-f(1)+\sum_{t=k+1}^N(h_t(k+1)-h_t(k)).
\]
These differences are nonincreasing: the next sum drops one nonnegative summand and each remaining marginal decreases. Thus \(U_N(k)\) is a concave sequence.

Successive incoming relative ranks are independent uniforms on \(\{1,\ldots,j\}\) at date \(j\), as follows from the insertion code bijection for uniform permutations. The next record after \(k\) arrives at \(j>k\) with probability \(k/[j(j-1)]\). It follows that the one-record gain is
\[
G_N(k)=U_N(k)-k\sum_{j=k+1}^N\frac{U_N(j)}{j(j-1)},\qquad
\frac{G_N(k+1)}{k+1}-\frac{G_N(k)}k=\frac{U_N(k+1)-U_N(k)}k. \tag{5}
\]
Let \(k_*\) be the earliest maximizer of \(U_N\). For \(k\ge k_*\), concavity makes \(U_N(j)\le U_N(k)\) for all \(j>k\), so \(G_N(k)\ge(k/N)U_N(k)>0\). For \(k<k_*\), \(G_N(k)/k\) is nondecreasing in \(k\) by (5) and concavity. Thus the set \(G_N(k)\ge0\) is a terminal interval, with first date \(k_N\) given by (5). The same backward induction as before proves the policy. Conditional on any observed history at a record the row payoff and continuation kernel are (4)–(5), so no history-dependent rule can improve it.

For the limiting cutoff define, for \(0<s\le1\),
\[
h(s)=\sum_{r\ge1}f(r)s(1-s)^{r-1},\qquad
u(x)=\int_x^1h(x/y)\,dy=x\int_x^1h(s)\frac{ds}{s^2},
\qquad
g(x)=u(x)-x\int_x^1u(y)\frac{dy}{y^2}. \tag{6}
\]
Uniformly for \(N\ge t\ge k\ge\delta N\) with each fixed \(\delta>0\), \(h_t(k)-h(k/t)\to0\). Indeed the tail at \(r\) of \(M_{k,t}\) is \(\prod_{i=0}^{r-1}(t-k-i)/(t-i)\) up to \(r\le t-k\), and zero after, and is bounded by \((1-\delta)^r\). For each fixed \(r\) the product differs from \((1-k/t)^r\) by \(o(1)\) uniformly, by comparing factors for \(t\ge\delta N\); if \(t-k<r\), both tail values are \(o(1)\). This bounds the payoff error by truncation since \(f\) is bounded. Uniform Riemann sums in (4)–(5) now give \(U_N(k)/N-u(k/N)\to0\) and \(G_N(k)/N-g(k/N)\to0\) uniformly for \(k\ge\delta N\). For the second sum use \(k/[j(j-1)]=N^{-1}(k/N)/(j/N)^2+O_\delta(N^{-2})\), and continuity of all integrands on \(\delta\le x\le y\le1\).

For nonconstant \(f\), the representation \(h(s)=f_\infty+\sum_{m\ge1}(f(m)-f(m+1))(1-(1-s)^m)\) gives \(h'(s)>0\) on \(0<s<1\); termwise differentiation is justified locally by geometric convergence. A single strictly positive rank decrement bounds \(h'(s)\) below by a positive constant on \(0<s\le1/2\). From (6), integration by parts yields
\[
u'(x)=-h(1)+\int_x^1 h'(s)\frac{ds}{s},\qquad
u''(x)=-h'(x)/x<0,\qquad
\left(\frac{g(x)}{x}\right)'=\frac{u'(x)}x.
\]
Thus \(u'\) tends to \(+\infty\) at zero, is negative at one, and crosses zero exactly once, at \(x_*\in(0,1)\). For \(x_*\le x<1\), \(g(x)\ge x u(x)>0\) since \(u\) decreases there. On \(0<x<x_*\), \(g(x)/x\) strictly increases and tends to \(-\infty\) as \(x\downarrow0\), by integrating \(u'(x)/x\). It has exactly one zero \(a_f\) in that interval. Fixing points with opposite signs on either side, (5) and the uniform limits trap \(k_N/N\to a_f\). For top \(m\), one can simply use \(h(s)=1-(1-s)^m\) in (6); top one gives the classical cutoff \(e^{-2}\). When \(f\) is constant the earlier acceptance date pathwise gives more holding dates, so \(k_N=1\).
