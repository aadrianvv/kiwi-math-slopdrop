# Strict dimension drop for arbitrary consistent flows on finite-power-moment Galton–Watson trees

Research draft, 18 December 2026. Proof checked independently internally; not externally refereed. [Lyons–Pemantle–Peres, Unsolved Problems Concerning Random Walks on Trees, Question 3.2 (1997, PDF p.9)](https://rdlyons.pages.iu.edu/pdf/opentree7.pdf#page=9) asks whether every consistent flow rule other than the limit-uniform rule on a leafless Galton–Watson tree has almost surely strictly smaller boundary Hausdorff dimension than \(\log m\). The problem list credits the same conjecture independently to Vadim Kaimanovich (April 1993). The question is also at the end of their [1995 ergodic theory paper, p.618, question (i)](https://www2.math.upenn.edu/~pemantle/papers/ergodictrees.pdf#page=26), which proves the result when the tested rule admits a finite stationary measure equivalent to the Galton–Watson law (Theorem 7.1). In this note no stationarity, transience, ergodicity, locality, or uniform positivity assumption is placed on the tested rule. The offspring law is assumed to have some finite \(1+\epsilon\) moment. This includes every bounded law. It is a partial answer to the original finite-mean question, not a claim outside that moment class.

**Theorem.** Let \(N\ge1\) be integer-valued, \(m=\mathbb EN>1\), and \(\mathbb E N^{1+\epsilon}<\infty\) for some \(\epsilon>0\). On a Galton–Watson tree \(T\) with this law, let \(U_T\) denote the limit-uniform measure on the boundary and let \(M(T)\) be any measurable consistent probability-flow rule, in the exact sense of LPP: when a descendant cone has positive flow, its conditional boundary measure is the rule applied to that descendant tree. If \(M(T)\ne U_T\) with positive probability, there is a constant \(d_M<\log m\) such that almost surely \(M(T)\) gives mass one to a Borel set of boundary dimension at most \(d_M\). We use the original boundary metric in which a depth-\(n\) cone has diameter at most \(e^{-n}\).

## 1. The limit-uniform spine, in both time directions

Write \(\mathbb P\) for the Galton–Watson law, \(Z_n\) for level sizes, and \(W(T)=\lim_n m^{-n}Z_n(T)\). We recall the relevant elementary moment facts. With \(p\in(1,\min(2,1+\epsilon)]\), conditioning on a generation and applying the centered independent-sum \(L^p\) inequality gives
\[
 \mathbb E\big|m^{-n-1}Z_{n+1}-m^{-n}Z_n\big|^p
 \le C_p m^{-n(p-1)}\mathbb E|N-m|^p .
\]
Thus the successive \(L^p\) norms are summable, \(W\in L^p\) and \(\mathbb E W=1\). Its distributional equation \(W=m^{-1}\sum_{i=1}^N W_i\) with independent descendant copies, and \(N\ge1\), show \(W>0\) almost surely: \(\mathbb P(W=0)\) is a fixed point of the offspring generating function, whose only fixed points in \([0,1]\) are \(0,1\), and the mean excludes \(1\). Taking the ratio of descendant generation sizes proves the cone formula
\[
 U_T([v])=\frac{W(T_v)}{m^n W(T)},\qquad |v|=n .
\]
Since every finite generation has only finitely many vertices, these identities and positivity hold for all descendants simultaneously.

The stationary law of the tree along a limit-uniform ray is \(Q(dT)=W(T)\mathbb P(dT)\). Write \(P\) for the transition operator on rooted trees down one \(U\)-selected edge. Indeed, for each \(n\) and integrable test \(f\),
\[
 P^n f(T)=\frac{\sum_{|v|=n}W(T_v)f(T_v)}{\sum_{|v|=n}W(T_v)},\quad
 \int P^n f\,dQ=m^{-n}\mathbb E\!\sum_{|v|=n}W(T_v)f(T_v)=\int f\,dQ .
\]
This also makes \(P\) a contraction on \(L^2(Q)\). No such identity is assumed for \(M\).

In the reversed **stationary \(Q\)-spine**, conditional on the chosen child tree, the parent has size-biased offspring \(P(N^*=k)=kp_k/m\), the child index is uniform among those \(k\), and the other child trees are independent Galton–Watson trees independent of all the above. This follows directly by multiplying the child selection probability \(W_i/\sum W_j\) by \(W(T)=m^{-1}\sum W_j\) in the product law for a parent; the factor after cancellation is \(W_i/m\). Therefore, backwards along this spine, the values of \(W\) follow
\[
 W_{i+1}=(W_i+S_i)/m,\qquad S_i=\sum_{j=1}^{N^*_i-1}\widetilde W_{ij},
\]
with independent identically distributed innovations \(S_i\), independent of the starting \(W_0\) of law \(Q(W\in\cdot)\). For some \(0<\eta\le\min(1,p-1)\), both \(\mathbb E_Q W^\eta\) and \(\mathbb E S^\eta\) are finite. For the latter use concavity and \(\mathbb EW=1\) conditional on \(N^*\).

For every fixed \(u>0\) there is a cutoff \(R\) such that under the forward stationary spine
\[
 \Pr_Q\big(\#\{0\le i<n: W(T_i)>R\}\ge u n\big)\le C e^{-c n}. \tag{1}
\]
Here is a direct proof using its reversed law. Choose \(1<r<m\), \(a=\min(1,r-1)/2\) and \(b_0=m/r>1\). Expand \(W_i=m^{-i}W_0+\sum_{j<i}m^{-(i-j)}S_j\). If \(W_i>R\), then either \(W_0>aR b_0^i\), or some \(S_j>aR b_0^{i-j}\): otherwise the initial contribution is at most \(R/2\), and the other contributions sum to at most \(aR\sum_{h\ge1}r^{-h}\le R/2\). A value \(x\) can account for at most \(\Lambda_R(x)={\bf1}_{x>aR}(1+\log_{b_0}(x/(aR)))\) such indices. For small enough \(\theta>0\), \(e^{\theta\Lambda_R(x)}\le C(1+x^\eta)\) uniformly for \(R\ge1\) and tends pointwise to one as \(R\to\infty\). Hence the count is bounded by \(\Lambda_R(W_0)+\sum_{j=0}^{n-2}\Lambda_R(S_j)\), whose exponential moment yields (1) once \(\log\mathbb E e^{\theta\Lambda_R(S)}<\theta u/2\). Reversing a finite stationary segment does not change its count.

## 2. A truncated rank-one estimate and exponential spine avoidance

For a function \(g\in L^2(Q)\) with \(\int g\,dQ=0\) and \(g=0\) when \(W>R\), the independent subtrees in generation \(n\) give
\[
 \lVert P^n g\rVert_{L^2(Q)}^2
 =m^{-n}\mathbb E \frac{\big|\sum_{|v|=n}W(T_v)g(T_v)\big|^2}{\sum_{|v|=n}W(T_v)}
 \le C_R m^{-n}\lVert g\rVert_{L^2(Q)}^2 . \tag{2}
\]
To check the bound, condition on generation size \(k\ge1\). The \(W_i\) in the denominator are independent copies with positive mean one. The summands \(Y_i=W_i g(T_i)\) are centered and have \(\mathbb E|Y_i|^2\le R\|g\|_{2,Q}^2\). On the event \(\sum W_i\ge k/4\), divide by \(k/4\) and use the unconditional variance of the sum for a bound \(4R\|g\|^2\). On its complement the quotient is at most \(\sum W_i|g(T_i)|^2\) by Cauchy–Schwarz. For each term, the bad denominator entails \(\sum_{j\ne i}W_j<k/4\), of probability at most \(C e^{-c k}\) by the lower-tail exponential Markov bound for iid positive random variables of mean one. Independence from \((W_i,g(T_i))\) bounds this contribution by \(C k e^{-c k}\|g\|^2\), uniformly also for small \(k\). This proves (2).

In particular, if \(D\subset\{W\le R\}\) is measurable, then
\[
 \lVert P^n{\bf1}_D\rVert_{L^2(Q)\to L^2(Q)}
 \le \sqrt{Q(D)}+o_R(1). \tag{3}
\]
Here the indicator is a multiplication operator. For \(g={\bf1}_D f\), center by \(g-(\int g\,dQ)h\) where \(h={\bf1}_{W\le R}/Q(W\le R)\) has bounded values, integral one, and the same truncated support. Apply (2) to this centered function. For the rank-one term, \(P^nh\to1\) in \(L^2(Q)\): conditional on \(Z_n\), the numerator and denominator of \(P^nh\) are sums of iid integrable variables with means one, and \(Z_n\to\infty\) almost surely since \(m^{-n}Z_n\to W>0\). The conditional weak laws give convergence in \(\mathbb P\)-probability, hence in \(Q\)-probability by absolute continuity; \(h\) is bounded. Finally \(|\int g\,dQ|\le\sqrt{Q(D)}\|f\|_{2,Q}\). Thus no untruncated centering of \(g\) or second moment of an untruncated \(W g\) is needed.

Let \(A\) be any fixed tree event of positive \(Q\)-probability. There are \(u,c>0\) for which
\[
 \Pr_Q(\#\{0\le i<n:T_i\in A\}\le un)\le C e^{-cn}. \tag{4}
\]
To prove it let \(D=A^c\cap\{W\le R\}\). Choose \(\rho\) strictly between \(\sqrt{1-Q(A)}\) and \(1\). Select \(u>0\) small in terms of \(\rho\), before choosing \(R\), so that the entropy of picking up to a \(2u\) fraction of positions is less than \(-(1-2u)\log\rho\). Choose \(R\) by (1) for this \(u\), and then a fixed block spacing \(\ell\) by (3) with \(\|P^\ell {\bf1}_D\|\le\rho\). Outside the exponentially small exceptional event in (1), any path in the left event of (4) has at most \(2un\) times outside \(D\). On at least one residue class modulo \(\ell\) the fraction outside \(D\) is at most \(2u\). For a chosen residue class with \(L\) observation times, and a prescribed set of \(j\) unrestricted positions, the probability all other observations are in \(D\) is bounded by \(\rho^{L-j-1}\): write the stationary path probability as the product of operators \(P^\ell\) or \(P^\ell{\bf1}_D\) after the first position, and use (3) and the \(L^2\) contraction of \(P^\ell\). Sum over \(j\le2uL\) and the \(\ell\) residue classes. The entropy choice makes this exponentially small in \(L\), and \(L\ge\lfloor n/\ell\rfloor\). This proves (4) without requiring a uniform mixing bound on trees with huge \(W\).

## 3. Defect affinity and a strict Hausdorff-dimension bound

Put \(M_i(T)=M(T)([i])\) and \(U_i(T)=U_T([i])\). If the two child splits agreed \(\mathbb P\)-almost surely, they would agree at every descendant almost surely (the union over all generations is countable), and consistency would then give identical boundary measures. Therefore there is \(\delta>0\) such that the local split difference event
\[
 A=\{T:d_{\rm TV}((M_i(T))_i,(U_i(T))_i)\ge\delta\}
\]
has positive \(Q\)-probability, since \(Q\) and \(\mathbb P\) are equivalent. On \(A\) the one-step affinity \(\sum_i\sqrt{M_i U_i}\le\sqrt{1-\delta^2}<1\) by Cauchy–Schwarz; elsewhere it is at most one.

Let \(H_n(T)=\sum_{|v|=n}\sqrt{M(T)([v])U_T([v])}\). Split its sum according to whether the ancestral ray through the first \(n\) vertices visits \(A\) at least \(un\) times, with \(u\) as in (4). On these paths the sum is at most \((\sqrt{1-\delta^2})^{un}\): divide each local affinity splitter by its sum to form probability transitions and then the product of the removed factors is at most this number along each indicated path. Zero factors contribute nothing. On the remaining paths, Cauchy–Schwarz bounds the sum by the square root of their \(U_T\)-mass. Its expectation under \(Q\) decays exponentially by (4) and Jensen. Consequently \(\mathbb E_Q H_n\le C e^{-c n}\) and Markov–Borel–Cantelli gives for almost every \(T\) an exponential bound \(H_n(T)\le e^{-c_0 n}\) eventually, with a fixed \(c_0>0\) (decreasing \(c_0\) below \(c\)). Equivalence transfers this to \(\mathbb P\).

To translate the affinity bound to dimension, first dispose of very small \(W(T_v)\). Its distribution function satisfies
\[
 F(x)\le p_1F(mx)+(1-p_1)F(mx)^2
\]
by the smoothing identity and nonnegativity of each term. Since \(F(x)\to0\) at zero and \(p_1<1\), iteration gives \(F(x)\le Cx^\gamma\) for some \(\gamma>0\) and \(0<x\le1\). At depth \(n\) the expected number of \(W(T_v)<e^{-an}\) vertices is at most \(C m^n e^{-\gamma a n}\). Thus for every fixed small \(a>0\), the limsup of these cones has almost surely dimension at most \(\log m-\gamma a\), by summing the expected \(s\)-Hausdorff cover costs for \(s>\log m-\gamma a\).

On the other cones \(U_T([v])\ge W(T)^{-1}e^{-n(\log m+a)}\). For \(\kappa>0\), the total \(M(T)\)-mass at level \(n\) of these cones with \(M(T)([v])< e^{-n(\log m-\kappa)}\) is at most
\[
 \sqrt{W(T)}\,e^{n(a+\kappa)/2} H_n(T) .
\]
Choose \(a,\kappa>0\) small with \((a+\kappa)/2<c_0\) and \(\kappa<\log m\). Those masses are summable. Almost every \(M(T)\)-ray outside the small-\(W\) limsup therefore eventually lies at all depths in cones of harmonic-rule mass at least \(e^{-n(\log m-\kappa)}\). There are no more than \(e^{n(\log m-\kappa)}\) such cones at depth \(n\), giving dimension at most \(\log m-\kappa\) for the set of rays eventually always in them. The union of this Borel set and the small-\(W\) limsup has full \(M(T)\)-measure and dimension at most \(\log m-\min(\gamma a,\kappa)<\log m\).

The condition \(\mathbb EN^{1+\epsilon}<\infty\) is only on the offspring, not on the rule. It yields the exponential cutoff estimate for the reversed limit-uniform spine, where the new argument obtains exponential avoidance for arbitrary measurable split defects. The original invariant-law method for harmonic measure and other stationary rules is credited above; it is not invoked on \(M\) here.
