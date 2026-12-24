# A total-variation obstruction to the Marciniak--Maślanka--Śniady Poisson rate

Let \(\lambda(n)\) be the Plancherel growth chain, \(L_n=\lambda_1(n)\) its longest row (row \(0\) in the French convention of the cited paper), and \(I_n=L_n-L_{n-1}\in\{0,1\}\). For any sequence \(q_n\in[0,1]\), put
\[
 D_n=d_{\rm TV}\bigl(\mathcal L(I_n,L_n),\
       {\rm Bernoulli}(q_n)\otimes\mathcal L(L_n)\bigr).
\]
**Theorem.** There is \(c>0\) such that
\[
 \sum_{N<n\le2N}D_n\ \ge\ cN^{1/3}
\]
for all sufficiently large integers \(N\), uniformly over the \(q_n\). In particular \(\limsup_n n^{2/3}D_n>0\). Thus [Marciniak--Maślanka--Śniady, *Poisson limit theorems for the Robinson--Schensted correspondence and for the multi-line Hammersley process*, Conjecture 2.3](https://arxiv.org/pdf/2005.13824#page=21) is false: for one observed step and one row it predicts joint TV \(O(n^{-5/6})\), even with the whole terminal diagram, which dominates the TV in its terminal longest-row marginal. Their qualitative Poisson limit and the possible refined rate for the one-step **unconditional** row-addition probability are not contradicted.

### 1. The one-step obstruction

Write \(p_n=\mathbb E I_n\), \(m_n=\mathbb E L_n\), and \(Y_n=L_n-m_n\). The [same paper, Proposition 2.8](https://arxiv.org/pdf/2005.13824#page=24) gives \(p_n\sim n^{-1/2}\). The [Baik--Deift--Johansson theorem on convergence of moments](https://arxiv.org/pdf/math/9810105) gives \(\mathbb E|Y_n|\le C n^{1/6}\) (convergence of the first two moments for \((L_n-2\sqrt n)/n^{1/6}\) more than suffices). This uses that under Plancherel measure \(L_n\) has the LIS law for a uniformly random permutation, by RSK. Total variation is the supremum over events; for a bounded signed test it controls the difference of expectations by twice the sup norm times the distance. Hence, for any bounded \(\psi\),
\[
 \left|\mathbb E[(I_n-p_n)\psi(Y_n)]\right|
 \le 3D_n\|\psi\|_\infty. \tag{1}
\]
Indeed test \(I_n\psi(Y_n)\) against the independent product with \(q_n\), and use the projection bound \(|q_n-p_n|\le D_n\).

Fix the block \(N<n\le2N\) and a common scale \(s=N^{1/6}\). Choose a fixed smooth convex \(f\ge0\) with \(f(0)=f'(0)=0\), \(0\le f''\le1\), and \(f''=1\) on \([-A,A]\) with compact support. Choose \(A\) large enough so that \(\Pr(|Y_n|\le As)\ge3/4\) throughout the block, by the above first-moment bound. In particular \(f'\) and \(f'''\) are bounded. Use the terminal expansion of \(\Phi_s(x)=s^2f(x/s)\) from \(Y_n\) backwards to \(Y_{n-1}\):
\[
 \Phi_s(Y_n)-\Phi_s(Y_{n-1})
  = (I_n-p_n)\Phi_s'(Y_n)
   -\tfrac12(I_n-p_n)^2\Phi_s''(Y_n)+\mathrm{Rem}_n, \tag{2}
\]
where \(\mathbb E|\mathrm{Rem}_n|\le C p_n(1-p_n)/s\), because \(\Phi_s'''\) is bounded by \(C/s\), \(|I_n-p_n|\le1\), and its second moment is \(p_n(1-p_n)\). The terminal variable in this expansion is essential: it is exactly the variable in the proposed independence estimate.

The absolute expectation of the linear term is at most \(CsD_n\) by (1). For the quadratic term let \(\psi=\Phi_s''\), which satisfies \(0\le\psi\le1\) and \(\mathbb E\psi(Y_n)\ge3/4\). The identity
\[
 (I_n-p_n)^2=p_n(1-p_n)+(1-2p_n)(I_n-p_n)
\]
and (1) give
\[
 \mathbb E[(I_n-p_n)^2\Phi_s''(Y_n)]
    \ge \tfrac34 p_n(1-p_n)-3D_n.
\]
For all sufficiently large \(N\) equations (1)--(2) therefore yield
\[
 \mathbb E\Phi_s(Y_n)-\mathbb E\Phi_s(Y_{n-1})
       \le CsD_n-c_0p_n(1-p_n) \tag{3}
\]
with fixed positive constants.

The total nonnegative potential at the initial time is at most
\(\mathbb E\Phi_s(Y_N)\le s\|f'\|_\infty\mathbb E|Y_N|=O(s^2)\). Summing (3), dropping the nonnegative terminal expectation, and using \(p_n\sim n^{-1/2}\) gives
\[
 Cs\sum_{N<n\le2N}D_n
    \ \ge\ c_0\sum_{N<n\le2N}p_n(1-p_n)-O(s^2)
    \ \ge\ c_1 N^{1/2}.
\]
Since \(s=N^{1/6}\) and \(s^2=N^{1/3}=o(N^{1/2})\), this proves the claimed block lower bound. It is a lower bound averaged over dyadic blocks, not a pointwise \(\Theta(n^{-2/3})\) assertion.

### 2. Exact conjecture and scope

Their section 2.2 permits any nonnegative \(\ell=\ell(m)=O(\sqrt m)\); take \(\ell=1\), observed row index cap \(k=0\), and \(n=m+1\). The recorded row symbol is precisely a two-state recoding of \(I_n\). In the independent comparison their equation (27) sets its probability to \(q_n=1/\sqrt{m}\) and leaves the final shape marginal exactly Plancherel. The conjecture bounds the distance (29) by \(O(\ell/m^{5/6})\). By projection this would imply \(\sum_{N<n\le2N}D_n=O(N^{1/6})\), contradicting the proved lower bound.

The obstruction comes from the effect of a fresh increment on the terminal statistic itself: centered increments drive the variance upward unless they correlate enough with the terminal profile. More directly, using untruncated squares one has the exact identity
\[
 \operatorname{Var}(L_n)-\operatorname{Var}(L_{n-1})
 =2p_n\left(\mathbb E[L_n\mid I_n=1]-m_n-\tfrac12\right)+p_n^2.
\]
The smooth bounded-derivative argument above avoids differentiating an asymptotic expansion or cutting conditional tails with logarithmic losses. It also leaves open pure jump-process approximation with **no terminal shape attached**. In their §2.7 the speculative marginal derivative estimate \(1-\sqrt n\,p_n=O(n^{-1/3})\) is distinct: even assuming it, the displayed Cauchy--Schwarz bound (39) has a square-root loss. The present proof does not require resolving that marginal estimate.

Targeted searches for the exact paper/conjecture number, the \(5/6\) exponent, and the one-step joint TV claim located the original preprint and published paper but no primary refutation or corrected rate. The exact positive limit is prior and explicitly retained, as is the older Aldous--Diaconis one-row Poisson law.
