# Finite-variance boundary for the centre-of-mass perimeter law

Continue the notation of the [centred-end hull theorem](xu-random-walk-centre-of-mass-hull-logarithmic-perimeter.md), with iid planar steps, \(\mu\ne0\), \(a=\|\mu\|/2\), transverse variance \(\sigma^2\), and \(D_n=P_n-2\|G_n\|\). Here **only** \(\mathbb E\|X_1\|^2<\infty\) is assumed. Then
\[
                        \frac{D_n}{\log n}
                             \longrightarrow \frac{\sigma^2}{6\|\mu\|}
                                      \qquad\text{in }L^1.                    \tag{1}
\]
However the Gaussian fluctuation centred at this exact coefficient times \(\log n\) need not hold under just this moment assumption. There is a single symmetric transverse increment law of variance one and a deterministic sequence \(n_j\to\infty\) for which, almost surely,
\[
       \frac{D_{n_j}-\log(n_j)/(6\|\mu\|)}{\sqrt{\log n_j}}\longrightarrow-\infty. \tag{2}
\]
This does not rule out a finite-variance CLT centred by another, law-dependent sequence or by the actual means. We do not assert an almost-sure version of (1) at this generality.

## 1. Uniform integrability of the logarithmic support scores

Write \(S^0_k=S_k-k\mu\) and \(R_k=\max_{j\le k}\|S^0_j\|\). Then \(\|R_k\|_2=O(\sqrt k)\). For \(w>0\) and \(\epsilon=\pm1\), let
\[
 M^\epsilon(w)=\sup_{k\ge0}(\epsilon G_{k,2}-wG_{k,1}),\qquad
 W^\epsilon(w)=\sup_{j\ge0}(\epsilon S^0_{j,2}-w S^0_{j,1}-2awj).
\]
Since the expression defining \(M^\epsilon\) at \(k\ge1\) is the average of the expressions defining \(W^\epsilon\) at \(1,\ldots,k\), we have \(0\le M^\epsilon\le W^\epsilon\).

Here is the requisite heavy-traffic estimate with an exact first-moment check. For centred independent steps \(\eta_i=\epsilon X_{i,2}-w(X_{i,1}-\|\mu\|)\), write \(d=2aw>0\). The recursion \(Q_{j+1}=(Q_j+\eta_{j+1}-d)_+\) from zero has the same one-time law as the maximum of the first \(j+1\) partial sums with drift \(-d\), by reversing the increments. In particular \(\mathbb E Q_j\uparrow\mathbb E W^\epsilon(w)\). Since
\[
            \mathbb E Q_{j+1}^2-\mathbb E Q_j^2
                      \le -2d\,\mathbb EQ_j+\mathbb E(\eta_1-d)^2,
\]
summing and using nonnegativity of the final square shows
\[
              w\mathbb EW^\epsilon(w)
                 \le \frac{\operatorname{Var}(\eta_1)+4a^2w^2}{4a}.           \tag{3}
\]
On scales \(j\sim w^{-2}t\), Donsker gives \(w\sum_{i\le j}(\eta_i-d)\Rightarrow \epsilon\sigma B(t)-2at\) in each bounded time window. The term from the longitudinal fluctuation has an extra \(w\), and is negligible uniformly in such windows by the maximal second-moment bound. For both \(M^\epsilon\) and \(W^\epsilon\), the probability of a positive value from an index at least \(T/w^2\) is at most \(C/T\), uniformly for \(0<w\le1\) and \(T\ge1\): on each dyadic interval \([J,2J]\) a positive value requires \(R_{2J}\ge c wJ\), hence its probability is at most \(C/(w^2J)\). The sum of this bound is \(O(T^{-1})\).

Thus \(w W^\epsilon(w)\) converges in law to \(\sup_{t\ge0}(\epsilon\sigma B(t)-2at)\) as \(w\downarrow0\). The latter has mean \(\sigma^2/(4a)\) (Brownian motion with negative drift has exponential upper hitting probabilities), also in the zero-variance case by direct evaluation. Fatou and (3) force convergence of the means, and therefore uniform integrability as \(w\downarrow0\). In particular all \(Z_s=e^{-s}(M^+(e^{-s})+M^-(e^{-s}))\) are uniformly integrable as \(s\to\infty\).

The same Donsker argument for running averages on each bounded time window, followed by the same late-index probability bound, gives
\[
               w(M^+(w)+M^-(w))\Rightarrow
                   \sum_{\epsilon=\pm1}\sup_{t\ge0}
                              \{\epsilon\sigma A(t)-at\}.
\]
Indeed the scaled centre process has limit \(A(t)=t^{-1}\int_0^t B(u)du\) in its transverse coordinate after removing the factor \(\sigma\), by the supremum-norm continuity of path averaging. The two maxima are from the same Brownian path. By Brownian scaling and [the exact mean computation](xu-random-walk-centre-of-mass-log-perimeter-exact-constant.md), the mean on the right is \(\sigma^2/(6a)\). Uniform integrability gives \(\mathbb E Z_s\to\sigma^2/(6a)\).

## 2. A logarithmic \(L^1\) law without a strong approximation

We show \(T^{-1}\int_0^T Z_s ds\to\sigma^2/(6a)\) in \(L^1\). Fix \(A>1\), put \(w=e^{-s}\), and truncate both maxima to indices between \(e^{-A}w^{-2}\) and \(e^{A}w^{-2}\), retaining also the value zero. Replacing the discarded small indices changes the \(w\)-scaled score in \(L^1\) by at most \(C(e^{-A/2}+w)\), by the maximal second-moment bound. The discarded large-index maximum can matter only on an event of probability \(Ce^{-A}\) by the late-index estimate above, and the error is bounded by the original score. Its \(L^1\) cost tends to zero as \(A\to\infty\), uniformly for large \(s\), by uniform integrability.

In the retained scores delete the first \(\lfloor e^{-2A}w^{-2}\rfloor\) **centred** increments, not the deterministic drift. Every affected centred average moves by at most \(R_{\lfloor e^{-2A}w^{-2}\rfloor}\) in norm, so its score after scaling by \(w\) changes in \(L^1\) by \(Ce^{-A}\). Finally clip the resulting nonnegative score at \(K\). The difference from \(Z_s\) is bounded by the preclipping error plus \((Z_s-K)_+\). Consequently this bounded modified score approximates \(Z_s\) in \(L^1\), with error tending uniformly to zero for large \(s\) as \(A,K\to\infty\).

At fixed \(A,K\), the modified scores at \(s,s'\) are independent whenever \(|s-s'|>2A+2\): the retained centred increment windows
\[
             \bigl(\lfloor e^{2s-2A}\rfloor,\ \lfloor e^{2s+A}\rfloor\bigr]
\]
are then disjoint. Thus the variance of their centred average over \(0\le s\le T\) is \(O(K^2(1+A)/T)\), by integrating the covariance only over pairs of times within this distance. Let \(T\to\infty\) first at fixed \(A,K\), then let both cutoffs tend to infinity. The \(L^1\) approximation of scores and \(\mathbb E Z_s\to\sigma^2/(6a)\) prove the claimed Cesàro law.

To transfer it to \(D_n\), use the exact equation (4) of the hull theorem. The endpoint term and the norm correction are bounded in \(L^1\): on \(R_n\le c_0n\) for a fixed sufficiently small \(c_0>0\), the last-half slope estimate (3) there bounds them by \(CR_n^2/n\); on the complement use the bound \(CR_n\) and \(\mathbb E[R_n;R_n>c_0n]\le \mathbb E R_n^2/(c_0n)\). The initial slope interval below \(n^{-1/2}\) contributes \(O(1)\) in \(L^1\) by \(R_n\); the interval above 1 does so by (3) with the original Cauchy weight \((1+w^2)^{-3/2}\). On \([n^{-1/2},1]\) replacing that weight by one costs \(O(1)\) in \(L^1\), by \(1-(1+w^2)^{-3/2}=O(w^2)\) and \(\mathbb EW^\epsilon(w)=O(1/w)\) on that interval.

It remains to replace the initial maxima up to \(n\) by \(M^\epsilon(w)\) on \([n^{-1/2},1]\). For \(w\in[n^{-1/2},e^A n^{-1/2}]\) the \(L^1\) cost is \(O(A)\) by (3). For \(w\ge e^A n^{-1/2}\), any difference requires a positive value at an index beyond \(n\), whose probability is at most \(C/(nw^2)\le Ce^{-2A}\) by the late-index bound. On a fixed high-slope interval \([w_0,1]\) the entire integral is \(O_{w_0}(1)\) in \(L^1\). On the remaining slopes below \(w_0\), after multiplying the difference by \(w\) its expectation tends uniformly to zero as \(A\to\infty\), for sufficiently small \(w_0\), by the uniform integrability just proved. Integrating \(dw/w\), dividing by \(\log n\), and letting \(A\to\infty\) proves the normalized error tends to zero in \(L^1\). The final support integral is exactly \(\int_0^{(1/2)\log n} Z_s ds\). This proves (1).

## 3. Failure at the exact CLT centering

Fix horizontal increments equal to \(2a>0\). Give the transverse increment symmetric atoms \(\pm h_j\) of total mass \(p_j\) and put all remaining mass at zero. Prescribe
\[
                 p_jh_j^2=\frac1{j(j+1)}.
\]
We choose the \(p_j\)'s very small and \(h_j\)'s accordingly. The full transverse variance is one and its \(j\)-truncated version, setting all labels above \(j\) to zero, has variance \(1-1/(j+1)\). These versions are coupled to a **single** iid sequence of labels and independent signs, with the same sign and amplitude retained for each label at most \(j\).

After choosing \(p_j,h_j\), choose \(n_j>n_{j-1}\) so large that \(\sqrt{\log n_j}/(j+1)\ge j\) and under the \(j\)-truncated law
\[
  \mathbb P\!\left(
  \left|\frac{D^{[j]}_{n_j}}{\log n_j}-
              \frac{1-1/(j+1)}{12a}\right|
                > \frac1{24a(j+1)}\right)\le 2^{-j}.
\]
Such a choice is possible by (1) applied to that fixed bounded law (alternatively by the stronger original theorem). Choose the next mass \(p_{j+1}\le 2^{-(j+2)}/n_j\), also small enough to make amplitudes increasing, with \(p_1\le1/4\). For any fixed \(j\), the probability that a label above \(j\) appears by \(n_j\) is at most \(n_j\sum_{l>j}p_l\le 2^{-j}\). Both kinds of exceptional events are summable, without any independence requirement across \(j\). Off their eventual union the truncated and full hulls coincide up to \(n_j\), and
\[
 \frac{D_{n_j}-\log(n_j)/(12a)}{\sqrt{\log n_j}}
       \le -\frac{\sqrt{\log n_j}}{24a(j+1)}\longrightarrow-\infty.
\]
This is (2). The obstruction is not an incorrect leading constant, but a variance mass invisible on each chosen horizon and large compared with the claimed second-order centering accuracy.
