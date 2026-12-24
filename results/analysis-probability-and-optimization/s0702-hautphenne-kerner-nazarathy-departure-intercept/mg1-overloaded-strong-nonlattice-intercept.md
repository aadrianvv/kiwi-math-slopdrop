# The overloaded \(M/G/1\) departure-variance intercept for strongly nonlattice service

[Hautphenne–Kerner–Nazarathy–Taylor, EJOR 242 (2015), p. 462, Conjecture 1](https://people.smp.uq.edu.au/YoniNazarathy/pub/queueVarOutputIntercepts_v18_submission1.pdf#page=8) asks for the constant term of \(\operatorname{Var}D(0,t]\) after subtracting the linear slope, under a finite third service moment, away from critical load. They note the intuitive overloaded comparison to a permanently busy renewal process but do not justify it, even for the slope. An arbitrary arithmetic service law can defeat the constant term: deterministic unit service already has persistent dependence on the fractional part of \(t\). Here we establish the positive overloaded case whenever the ordinary service renewal mean and variance have their classical linear-plus-constant asymptotes, in particular for **strongly nonlattice** service. This does not assume the corresponding expansion for every merely nonarithmetic renewal law.

## 1. Initial-state and service scope, formula

Consider the FCFS queue with Poisson arrivals of rate \(\lambda\), independent iid future service lengths \(B_j\ge0\), \(m=\mathbb EB_j>0\), \(m_3=\mathbb EB_j^3<\infty\), and \(\lambda m>1\). An independent initial list has \(Q_0\) customers and total residual work \(W_0\), with \(\mathbb E(Q_0^2+W_0^2)<\infty\); count the origin after any immediately forced zero-duration services. For example, any independent count of finite variance with iid fresh initial work satisfies this. For a work-conserving nonpreemptive rule that reveals each iid service size only when starting that job, with all initial sizes fresh, the departure count has the same law as for FCFS (reordering unseen iid sizes does not change the successive service-length law). No assertion is made for service-size-aware discipline changes.

Write \(A_j\) for the \(j\)-th arrival epoch, \(S_j=\sum_{i=1}^j B_i\), \(S_0=0\), and
\[
 J_j=\max(0,\max_{1\le i\le j}(A_i-S_{i-1})),\quad
 I_j=(J_j-W_0)_+,\quad J_0=I_0=0,\quad I_\infty=\lim_j I_j .
\]
Thus \(I_\infty\) is the total idle time. Put \(\kappa=\operatorname{Var}(B_1)/m^3\). Let \(b_{\rm ren}\) denote the ordinary service renewal variance intercept. Then
\[
 \operatorname{Var}D(0,t]=\kappa t+b+o(1),
 \quad
 \boxed{\displaystyle
 b=b_{\rm ren}-\kappa\,\mathbb E(W_0+I_\infty)
  +\operatorname{Var}\!\left(Q_0-\frac{W_0+I_\infty}{m}\right)
  +\frac{2}{m^2}\sum_{j\ge1}\operatorname{Cov}(B_j,I_\infty).}                \tag{1}
\]
The series converges absolutely. The proof does not require a rate for the remainder of the renewal asymptote. In particular it does not condition future service lengths on the event of being in the final busy period.

**Renewal input and priority.** Write \(N(x)=\#\{j\ge1:S_j\le x\}\) for \(x\ge0\), and \(N(x)=0\) for \(x<0\). We use
\[
 \mathbb EN(x)=x/m+b_1+o(1),\qquad
 \operatorname{Var}N(x)=\kappa x+b_{\rm ren}+o(1)\quad(x\to+\infty).             \tag{2}
\]
For \(\liminf_{|\xi|\to\infty}|1-\mathbb E e^{i\xi B_1}|>0\), these follow from the ordinary key renewal theorem and [Daley–Mohan, *Annals of Probability* 6 (1978), 516–521](https://doi.org/10.1214/aop/1176995536), Condition \(B_\rho\) with the third moment, or [Daley–Miyazawa, *J. Appl. Probab.* 56 (2019), arXiv Proposition 4.2 and following remarks](https://arxiv.org/pdf/1712.06278#page=12). In particular they hold if some convolution power of the service law has a nonzero absolutely continuous component (Smith's earlier spread-out case). For positive increments the latter reference gives
\[
 b_1=\frac{\mathbb EB_1^2}{2m^2}-1,\qquad
 b_{\rm ren}=-\frac{2\mathbb EB_1^3}{3m^3}
       +\frac{5(\mathbb EB_1^2)^2}{4m^4}-\frac{\mathbb EB_1^2}{2m^2}.
\]
Adding or excluding the deterministic renewal at zero changes only the mean constant. The first paper's conjecture and its introductory renewal discussion do not replace these actual renewal hypotheses. Targeted searches for its overloaded \(M/G/1\) intercept did not locate the queue-transfer proof or formula (1).

If \(q=\Pr(B_1>0)<1\), the positive durations \(Y_i\) have the conditional law given positivity. The initial zero run and the zero runs after each positive duration are iid geometric \(G_i\) on \(\{0,1,\ldots\}\) with mean \((1-q)/q\), variance \((1-q)/q^2\), independent of all the \(Y_i\). For \(x\ge0\), \(N(x)=G_0+\sum_{i=1}^{N_Y(x)}(1+G_i)\). This transfers (2) to the nonnegative durations: the mean is \((1-q)/q+\mathbb EN_Y(x)/q\) and the variance is \(((1-q)(1+\mathbb EN_Y(x))+\operatorname{Var}N_Y(x))/q^2\). Substituting \(\mathbb E Y_i^r=\mathbb EB_i^r/q\) gives the same constants above. Strong nonlattice is preserved because \(1-\phi_B=q(1-\phi_Y)\).

## 2. Record cutoff and active service clock

The cumulative idle time increases only when the prefix has run out of work. Just before arrival \(j\), the workload is \(W_0+S_{j-1}-A_j+I_j\), and the least additional idle time making this nonnegative is
\(I_j=\max(I_{j-1},A_j-W_0-S_{j-1})\). This verifies the displayed record formula (including a zero mark or a completion at the boundary).

For some small \(\theta>0\), the variables \(E_j=A_j-A_{j-1}\) satisfy
\(\xi:=\mathbb E e^{\theta E_1}\mathbb E e^{-\theta B_1}<1\), since their mean is \(1/\lambda<m\). In particular
\[
 \Pr(A_j-S_{j-1}>u)\le C \xi^{j-1}e^{-\theta u}\qquad (u\ge0).                \tag{3}
\]
This bounds the tail of \(J_\infty\) exponentially and the probability that any positive record occurs after index \(j\) by \(C\xi^j\). Also the last strict increase of \(J\) occurs by calendar time \(t\) with probability \(1-O(e^{-ct})\): split the possible last index at \(\lfloor\lambda t/2\rfloor\) and apply the exponential bound for the sum of that many exponential interarrivals. The exceptional event here depends only on future input, not the initial list. An initial workload can remove later increases but cannot introduce them, by \(I_j=(J_j-W_0)_+\).

Let \(C_0(x)\) count initial-list completions in the first \(x\) units of actual service, with \(C_0(x)=0\) for \(x<0\) and \(C_0(x)=Q_0\) for \(x\ge W_0\). Define the approximating count
\[
 Z_j(t)=C_0(t-I_j)+N(t-W_0-I_j),\qquad j\in\mathbb N_0\cup\{\infty\}.
\]
After the final idle interval, the departure count is \(Z_\infty(t)\). Indeed time \(t-I_\infty\) has been spent serving the initial prefix and then the arrivals in index order, with no later idle interval. If there was no idle time, the same identity holds for all positive times. Zero services do not change this conclusion: after the last idle interval all due instantaneous completions can be made without an interruption by a future arrival. A completion at precisely a new Poisson arrival has probability zero.

For every fixed \(p\), \(\mathbb E N(t)^p=O((1+t)^p)\): for \(\eta>0\), \(\Pr(N(t)\ge k)\le e^{\eta t}(\mathbb E e^{-\eta B_1})^k\), and the geometric base is less than 1. Both \(D(0,t]\) and \(Z_\infty(t)\) are bounded by \(Q_0+A(0,t]+N(t)\), where \(A(0,t]\) is the Poisson arrival count. On the exponentially rare exception to the calendar bound above, this domination, fourth moments of the counts, and independence of the initial list show \(\|D(0,t]-Z_\infty(t)\|_2=O((1+t)e^{-c't})\). Hence their variances differ by \(o(1)\).

## 3. Uniform telescoping in the record index

Fix \(j\), and condition on the initial list, \(A_1,\ldots,A_{j+1}\) and \(B_1,\ldots,B_{j+1}\); denote this information by \(\mathcal H_{j+1}\). The two cutoffs \(I_j,I_{j+1}\) are now fixed, and the service lengths after index \(j+1\) remain iid. For \(\ell=j,j+1\), with \(v_\ell=t-W_0-S_{j+1}-I_\ell\), the conditional law of \(Z_\ell(t)\) is deterministic if \(v_\ell<0\), and is \(Q_0+j+1+N'(v_\ell)\) if \(v_\ell\ge0\), with \(N'\) an independent copy of \(N\). In the negative case only the initial list and at most \(j+1\) known services can contribute.

The conditional variances therefore equal \(V(v_\ell)\) for \(V(x)=\operatorname{Var}N(x)\), zero at negative arguments. By (2) and the bounded-on-compacts moment estimate, \(V(x)=\kappa x_++O(1)\) uniformly on the real line. Their difference is zero if \(I_{j+1}=I_j\) and is otherwise bounded by \(C(1+I_{j+1}-I_j)\), even when one argument is negative. The conditional means, after subtracting \(t/m\), are both bounded in absolute value by
\[
 U_j=C(1+Q_0+W_0+j+S_{j+1}+J_{j+1}) .
\]
This uses the bounded remainder of the renewal mean for nonnegative arguments. In the negative case \(t/m\le (W_0+S_{j+1}+J_{j+1})/m\) and the known count is at most \(Q_0+j+1\). The means are equal off the event \(E_j=\{A_{j+1}>S_j\}\), which contains all strict increases of \(I\). By (3), \(\Pr(E_j)\le C\xi^j\). The initial terms in \(U_j\) have second moments and are independent of \(E_j\); the other terms have third moments \(O((j+1)^3)\) since \(J_{j+1}\le A_{j+1}\). Hölder gives
\[
 \mathbb E[U_j^2;E_j]\le C(j+1)^2 e^{-c j}.
\]
For the conditional-mean contribution to total variance, if \(a,a'\) are the two centered conditional means, then \(|\mathbb E(a'^2-a^2)|\le4\mathbb E[U_j^2;E_j]\). Moreover \(|(\mathbb Ea')^2-(\mathbb Ea)^2|\le4\,\mathbb EU_j\,\mathbb E[U_j;E_j]\), also exponentially small times \((j+1)^2\) by Hölder. The conditional-variance contribution has the same bound. Thus, uniformly in the calendar time \(t\ge0\),
\[
 |\operatorname{Var} Z_{j+1}(t)-\operatorname{Var} Z_j(t)|
       \le C(j+1)^2 e^{-c j}.                                                \tag{4}
\]
For each \(t\), \(I_j\) is eventually \(I_\infty\) almost surely by (3), and \(Z_j(t)\to Z_\infty(t)\) in \(L^2\) by domination. Equation (4) consequently gives a uniformly vanishing error for truncating the variance at index \(j\). This is the needed comparison at constant order; taking a growing record cutoff directly would multiply a possibly slowly decaying renewal remainder.

## 4. The constant after removing the cutoff

For a fixed \(j\), condition on \(\mathcal H_j\). Eventually the remaining time \(t-W_0-S_j-I_j\) is positive for every realization. From (2) the centered conditional mean \(\mathbb E[Z_j(t)\mid\mathcal H_j]-t/m\) converges to
\[
 Q_0+j-\frac{W_0+S_j+I_j}{m}+b_1
\]
in \(L^2\), using the fixed-\(j\) version of the same domination. Likewise the conditional variance minus \(\kappa t\) converges in \(L^1\) to \(b_{\rm ren}-\kappa(W_0+S_j+I_j)\): before crossing the prefix endpoint \(t\) is bounded by that prefix/time shift, and afterwards (2) has bounded remainder. Total variance gives the intercept
\[
 b_j=b_{\rm ren}-\kappa\,\mathbb E(W_0+S_j+I_j)
          +\operatorname{Var}\!\left(Q_0-\frac{W_0+S_j+I_j}{m}\right).
\]
The terms \(\kappa\,\mathbb ES_j\) and \(\operatorname{Var}(S_j)/m^2\) cancel exactly. By (3), \(\|I_\infty-I_{j-1}\|_2\le C e^{-c j}\) (use \(J_\infty\) with finite fourth moment and the event of a later positive record). Since \(I_{j-1}\) is independent of \(B_j\), \(|\operatorname{Cov}(B_j,I_\infty)|\le Ce^{-c j}\). The same bound and \(\|S_j-\mathbb ES_j\|_2=O(\sqrt j)\) allow substitution of \(I_\infty\) for \(I_j\) in \(\operatorname{Cov}(S_j,I_j)\). Thus \(b_j\) converges to (1), and (4) lets us take the limit in the intercept. The exponentially accurate calendar approximation then gives (1) for the actual departure count.
