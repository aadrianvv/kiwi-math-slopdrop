# Supercritical CLEAR under stochastic subadditivity, without an i.i.d. lift

Aldous–Miyazawa–Rolski's [2001 paper, §5, printed p. 631](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/12F1B55C700A701D45D1D890EDA69E22/S0021900200018799a.pdf/on_the_stability_of_a_batch_clearing_system_with_poisson_arrivals_and_subadditive_service_times.pdf#page=11) proposes studying random batch durations via their marginal stochastic subadditivity. The advertised reduction to an i.i.d. pathwise subadditive representation fails (see the separate triple counterexample). Nevertheless there is a direct one-sided complete-convergence estimate for stochastic subadditivity alone. It yields the full strictly supercritical embedded transience left partial in [Proposition 3.2, printed p. 630](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/12F1B55C700A701D45D1D890EDA69E22/S0021900200018799a.pdf/on_the_stability_of_a_batch_clearing_system_with_poisson_arrivals_and_subadditive_service_times.pdf#page=10), and the exact CLEAR phase profile, also with genuine stochastic service. No independent-per-item latent representation is used.

## 1. A distributional subadditive lemma

Let \(Y_n\ge0\), \(Y_0=0\), be laws satisfying
\[
 Y_{m+n}\ \le_{\rm st}\ Y_m+Y'_n
 \tag{1}
\]
where the two summands on the right are independent and the prime denotes the stated marginal law, not a pre-existing random coupling across sizes. Assume \(M=\mathbb EY_1<\infty\). Then \(f(n)=\mathbb EY_n\le nM\) is subadditive, so \(f(n)/n\to\beta=\inf_{n\ge1}f(n)/n\). In fact, for every \(a>0\),
\[
 \boxed{\displaystyle
 \sum_{j\ge0}\ \sup_{2^j\le n<2^{j+1}}
       \Pr\!\left(\left|Y_n/n-\beta\right|>a\right)<\infty.}
 \tag{2}
\]

First, \(Y_n/n\to\beta\) in \(L^1\) in the sense of deviations from the constant. Iterating (1) gives, for every fixed \(m\), stochastic domination by the sum of \(\lfloor n/m\rfloor\) independent copies of \(Y_m\) plus an independent remainder of mean at most \(mM\). The weak law and Markov show that for every \(a>0\), after choosing \(m\) with \(f(m)/m<\beta+a/2\), \(\Pr(Y_n/n>\beta+a)\to0\). The \(Y_n/n\) are uniformly integrable: they are dominated by the average of \(n\) i.i.d. copies of \(Y_1\), and for those averages the expected part on \(\{\mathrm{average}>2K\}\) is at most \(2\mathbb E[Y_1;\,Y_1>K]\) by splitting off values at most \(K\). Thus \(\mathbb E(Y_n/n-\beta)_+\to0\), and \(f(n)/n\to\beta\) gives the same for the negative part.

**Lower deviations along dilations.** For any fixed positive integer \(r\) define \(X_j=Y_{r2^j}/(r2^j)\) and \(m_j=\mathbb E X_j\). By (1), \(m_j\downarrow\beta\), where the limit is the full integer Fekete limit, not a potentially different dyadic infimum. Take independent \(X_j,\widetilde X_j\) of the \(j\)th law, and couple the \((j+1)\)st law with their average so that
\[
 X_{j+1}=\tfrac12(X_j+\widetilde X_j)-D_j,\qquad D_j\ge0,\qquad
 \mathbb E D_j=m_j-m_{j+1}.
\]
This is a separate scalar stochastic-order coupling for each \(j\) and \(r\); no consistency between these couplings is asserted. For example, the randomized distributional rank of the average, uniform over its CDF jump interval if it is an atom, can be used in the smaller law's inverse distribution function.

Let \(U_j=(m_j-X_j)_+\) and let \(\widetilde U_j\) be the copy from \(\widetilde X_j\). Since \(m_{j+1}\le m_j\), the positive-part inequality yields
\[
 U_{j+1}\le (U_j+\widetilde U_j)/2 + D_j .
\]
Both \(U_{j+1}\) and \((U_j+\widetilde U_j)/2\) are at most \(M\). The difference of their squares is therefore bounded above by \(2M D_j\), regardless of the size of the deficit. By the independence of the two copies,
\[
 \mathbb E U_{j+1}^2\le \mathbb E U_j^2-\tfrac12\operatorname{Var}(U_j)
                  +2M(m_j-m_{j+1}).
 \tag{3}
\]
Summing telescopes both the second-moment differences and the last term. Thus \(\sum_j\operatorname{Var}(U_j)<\infty\); and the \(L^1\) estimate already proved gives \(\mathbb E U_j\to0\). Chebyshev shows
\[
 \sum_j\Pr(Y_{r2^j}/(r2^j)<\beta-a)<\infty
 \quad\text{for every }r\ge1,\ a>0.
 \tag{4}
\]

**Uniform lower deviations within bands.** It suffices to take \(0<a<\beta\); otherwise the strict lower event is empty. Fix a sufficiently large power of two \(R=2^d\) with \(2M/R<a/2\). For \(j\ge d\) and \(n\in[2^j,2^{j+1})\), round \(n\) up to the nearest \(m=r2^{j-d}\) with \(R\le r\le2R\). Then \(0\le m-n\le n/R\). By Markov's inequality \(Y'_{m-n}\le2M(m-n)\) with probability at least \(1/2\), including the case \(m=n\). On its independent intersection with \(Y_n<(\beta-a)n\), the sum \(Y_n+Y'_{m-n}<(\beta-a/2)m\). Equation (1) gives
\[
 \Pr(Y_n/n<\beta-a)\le 2\Pr(Y_m/m<\beta-a/2).
\]
There are finitely many dilation seeds \(r\), fixed before \(j\) grows; (4) now sums the bandwise supremum.

**Uniform upper deviations within bands.** Fix \(m\) with \(\mu=\mathbb E Y_m\le m(\beta+a/4)\). Use one sequence of independent \(V_i\) of law \(Y_m\) and a separate \(W\) distributed as the sum of \(m\) i.i.d. copies of \(Y_1\). For each \(n\) separately, \(Y_n\) is stochastically dominated by \(\sum_{i=1}^{\lfloor n/m\rfloor}V_i+W\); the same sequence can be used to bound these marginal probabilities. On the band \(b\le n<2b\), \(b=2^j\), the resulting upper deviation probability is at most
\[
 \Pr\!\left(\max_{q\le2b}\sum_{i=1}^q(V_i-\mu)>ab/2\right)
                 +\Pr(W>ab/4).
\]
The second term is summable over dyadic \(b\) by integrability. For the first term exclude the event that one of the \(2b\) copies exceeds \(b\), costing at most \(2b\Pr(V_1>b)\). For truncated copies \(V_i\mathbf 1_{\{V_i\le b\}}\), their mean is at most \(\mu\), so the original centered sum on the retained event is at most the sum centered at the truncated mean. Kolmogorov's maximal inequality costs at most \(C_a b^{-1}\mathbb E[V_1^2;\,V_1\le b]\). The sums of both costs over dyadic \(b\ge1\) are bounded by a constant times \(\mathbb E V_1\), by summing the geometric weights pointwise in \(V_1\). This completes (2) using only a first moment.

## 2. Exact embedded escape in the stochastic CLEAR model

Arrivals are Poisson of rate \(\lambda>0\), customer types i.i.d. and independent of arrivals. At each service start, CLEAR serves all waiting tasks; if none are waiting, it waits for the first arrival. Service of a finite list is sampled from a measurable kernel on its types by a fresh independent seed. With independent type lists and seeds, the averaged laws \(Y_n\) of durations for \(n\) tasks obey (1) whenever the service kernel satisfies the ordinary stochastic-order subadditivity of the original §5. We need only (1) for those averaged laws; an abstract size-dependent model with these laws is also covered. Suppose \(M<\infty\) and \(\rho=\lambda\beta>1\).

Let \(A_k\) count the arrivals during the \(k\)th service, \(A_0=0\); the size of service \(k+1\) is \(b_{k+1}=\max(1,A_k)\). Write \(S_{k+1}\) for its service duration. Reveal job types for the next batch only at its service start and seed its duration then. The previous arrival count, arrival epochs, types used so far, and durations used so far do not reveal the waiting jobs' new types. When \(A_k=0\), the single input during the ensuing wait also has an independent type. Conditional on the past through that decision on batch size but before the type/seed revelation, \(S_{k+1}\) therefore has law \(Y_{b_{k+1}}\); given its duration, the independent Poisson arrival count during it has mean \(\lambda S_{k+1}\). This proves the exact Markov transition and allows the following conditional estimates even with the enlarged past retaining previous durations. Poisson simplicity and independence rule out an arrival coincident with the completion of a strictly positive-duration service. Zero service creates no new arrivals.

For each fixed \(1<q<\rho\), put
\[
 p_j(q)=\sup_{2^j\le a<2^{j+1}}
          \Pr(A_{k+1}<qa\mid A_k=a).
\]
By (2) and the Poisson lower-tail Chernoff bound, \(\sum_j p_j(q)<\infty\): choose \(v<\beta\) with \(\lambda v>q\); conditional on \(Y_a\ge va\) the failure probability is at most \(e^{-ca}\). Start at \(a\ge2^J\) and stop at the first step not growing by \(q\). On every stopped history the pre-step states, including the last state if a failure occurs, visit each band at most \(D=\lceil\log 2/\log q\rceil+1\) times, and never visit a band below \(J\). Summing the conditional failure probabilities over possible first-failure steps gives
\[
 \Pr_a(\text{some failure to grow by }q)
       \le D\sum_{j\ge J}p_j(q).
 \tag{5}
\]
Indeed the stopped sum of the bandwise upper bounds is bounded pathwise by the right side. At sufficiently large \(J\) it is less than one, giving positive probability of escape. The chain is irreducible: \(Y_1>0\) with positive probability since \(\beta>0\), so zero can reach every state, and each finite-duration law has a positive Poisson-zero probability. It follows that the chain is transient and \(A_k\to\infty\) almost surely.

From every initial state the first hit of \([2^J,\infty)\) is thus finite. By (5) and the strong Markov property, the probability of any failure to grow by \(q\) after that hit is at most the right side of (5). Infinitely many failures would imply a failure after each such hit; sending \(J\to\infty\) shows there are only finitely many failures almost surely. Fix one \(q>1\). The actual chain thus eventually visits each dyadic band at most \(D\) times. Applying conditional Borel–Cantelli to (2) on these actual visited sizes gives \(S_{k+1}/A_k\to\beta\) almost surely. Likewise the Poisson mixture and (2) give summable bandwise bounds for \(\big|A_{k+1}/A_k-\rho\big|>a\), for any \(a>0\): on \(Y_{A_k}/A_k\) in a sufficiently small fixed neighborhood of \(\beta\), the conditional Poisson error is at most \(2e^{-c_a A_k}\), and the complement is controlled by (2). Conditional Borel–Cantelli again gives
\[
 \frac{A_{k+1}}{A_k}\longrightarrow\rho
 \quad\text{and}\quad
 \frac{S_k}{b_k}\longrightarrow\beta
 \qquad\text{almost surely}.
 \tag{6}
\]
Only eventually positive states enter these ratios. The original deterministic proof uses a simultaneous pathwise bound over all policies; this stochastic argument is for CLEAR and makes no such all-policy assertion.

## 3. Calendar-time profile

Eventually \(A_k>0\), so if \(\gamma_k\) is the \(k\)th service start we have \(\gamma_{k+1}=\gamma_k+S_k\), with \(b_k=A_{k-1}\). From (6), \(b_{k+1}/b_k\to\rho>1\) and by Stolz–Cesàro
\[
 \gamma_k/b_k\longrightarrow \beta/(\rho-1),\qquad
 \gamma_{k+1}/\gamma_k\longrightarrow\rho.
\]
For \(t\in[\gamma_k,\gamma_{k+1})\), the total number present, counting customers still being served, is \(L(t)=b_k+N(t)-N(\gamma_k)\). The Poisson strong law, uniformly within each late interval as its left endpoint tends to infinity, gives
\[
 L(t)/t=\lambda-\frac{\lambda}{\rho(t/\gamma_k)}+o(1).
\]
So the almost-sure set of limiting values is again exactly \([\lambda(1-\rho^{-1}),\,\lambda(1-\rho^{-2})]\), with endpoints realized at starts and asymptotically just before completions. The embedded size has \(k^{-1}\log A_k\to\log\rho\). These assertions concern strictly supercritical load and do not address the critical embedded chain or the original competitive-policy question.

**Prior boundary.** The original deterministic paper proves the strictly positive-recurrent calendar criterion and gives a partial sufficient Laplace condition for embedded transience, not the estimates above. Targeted exact-title and stochastic-subadditivity/dyadic complete-convergence searches did not locate (2) or this full random-duration overload theorem. The key new ingredient in this argument is the explicitly telescoping one-sided variance in (3), not independence of complete service schedules across hypothetical batch splits.
