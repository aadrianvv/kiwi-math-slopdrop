# An overloaded \(M/G/1\) with bounded nonlattice service and no variance intercept

[Hautphenne–Kerner–Nazarathy–Taylor, EJOR 242 (2015), p. 462, Conjecture 1](https://people.smp.uq.edu.au/YoniNazarathy/pub/queueVarOutputIntercepts_v18_submission1.pdf#page=8) asks for a linear-plus-constant asymptote for the \(M/G/1\) departure-count variance when the service law has a third moment and the load is not critical. The overloaded assertion fails even for bounded nonlattice service from an empty state, and the error after subtracting the correct linear term need not even be bounded.

**Theorem.** Let \(\alpha>2\) be a Liouville irrational, for example \(3+\sum_{j\ge2}10^{-j!}\), and let the iid service length \(B\) be uniform on \(\{1,2,\alpha\}\). This law is not supported on any translated lattice. Start the FCFS \(M/G/1\) empty with Poisson arrival rate \(\lambda>1/m\), where \(m=\mathbb EB\). With \(\kappa=\operatorname{Var}(B)/m^3\) and \(D(t)=D(0,t]\), we have
\[
 \operatorname{Var}D(t)=\kappa t+O(\sqrt{1+t}),
 \qquad
 \sup_{t\ge1}\frac{\left|\operatorname{Var}D(t)-\kappa t\right|}{t^\beta}=\infty
 \quad\text{for every }0\le\beta<\tfrac12 .
\]
The same two assertions hold for the ordinary renewal count with the same durations. In particular this is not the arithmetic phase effect for deterministic service: excluding lattice laws is insufficient for a constant intercept. The theorem does not claim that strong nonlattice is necessary in every case. For this same ordinary renewal law the residual mean error \(\mathbb ER(t)-\mathbb EB^2/(2m)\) is not absolutely integrable, contrary to the finite-third-moment direct-Riemann-integrability speculation in [Daley–Miyazawa, §4, after (4.13)](https://arxiv.org/pdf/1712.06278#page=13).

**Literature scope.** [Daley–Mohan (1978)](https://doi.org/10.1214/aop/1176995536), conditions \(A_\epsilon,B_\rho\), and [Daley–Miyazawa (2019), arXiv Proposition 4.2 and Appendix A.2](https://arxiv.org/pdf/1712.06278#page=12) give the ordinary renewal variance intercept with extra hypotheses, including strong nonlattice with the third moment, and the latter supplies the overshoot--martingale decomposition used below. [Carlsson (1983)](https://www.jstor.org/stable/2243581) studies the weak-nonlattice obstruction to rates for the **renewal mean**, and [Carlsson–Nerman (1986)](https://doi.org/10.1137/1131038) study almost-lattice probabilities. The argument here uses a double renewal denominator for the **variance**, and proves that the obstruction survives in the overloaded queue despite its continuously distributed total idle time. Targeted searches did not locate these variance obstructions or the queue transform factor below. This does not concern the equilibrium renewal count or a stable or critically loaded queue.

## 1. An exact ordinary renewal transform

Set \(S_j=\sum_{i\le j} B_i\), \(S_0=0\), and \(N(t)=\#\{j\ge1:S_j\le t\}\) for \(t\ge0\), zero for \(t<0\). Write \(V(t)=\operatorname{Var}N(t)\). Let \(T=N(t)+1\) be the first index with \(S_T>t\), \(R=S_T-t\) the overshoot, and \(M_T=\sum_{i\le T}(1-B_i/m)\). Since \(B_i\ge1\), \(T\le \lfloor t\rfloor+1\) deterministically. Optional stopping of the centered martingale and of its square minus its predictable quadratic variation gives
\[
 \mathbb E M_T=0,\quad
 \mathbb E M_T^2=\frac{\operatorname{Var}(B)}{m^2}\mathbb ET,\quad
 T=\frac{t+R}{m}+M_T,\quad
 \mathbb ET=\frac{t+\mathbb ER}{m}.
\]
The overshoot is bounded by \(\alpha\); the piece \(\mathbb E[R(1-B_T/m)]\) is therefore bounded uniformly in \(t\). Consequently
\[
 V(t)-\kappa t=g(t)+\frac2m H(t),\quad \|g\|_\infty<\infty,\qquad
 H(t)=\mathbb E\left[R\sum_{i<T}(1-B_i/m)\right].                             \tag{1}
\]
Here \(g(t)=\kappa\mathbb ER+\operatorname{Var}(R)/m^2+2\mathbb E[R(1-B_T/m)]/m\).
The same identities and Cauchy--Schwarz give the claimed \(O(\sqrt{1+t})\) bound for \(V(t)-\kappa t\). In particular the mean renewal remainder \(\mathbb EN(t)-t/m=\mathbb ER/m-1\) is bounded without any renewal asymptotic theorem.

Let \(F\) be the law of \(B\), \(U=\sum_{j\ge0}F^{*j}\), \(\nu(db)=(1-b/m)F(db)\), \(z(t)=\mathbb E(B-t)_+\) for \(t\ge0\), and extend these ordinary functions by zero at negative times. Writing \(r(t)=\mathbb E R\), the renewal whose last pre-crossing sum is \(S_j\) contributes \(z(t-S_j)\) in expectation; hence \(r=z*U\). On \(\{S_i\le t\}\), conditional on the marks through \(i\), the remaining expected overshoot is \(r(t-S_i)\). Summing over \(i\ge1\) proves \(H=r*U*\nu=z*U*U*\nu\). These identities include exact renewals at \(t\); a duration ending at \(t\) contributes zero to \(z\), and the strictly next duration instead supplies the overshoot.

Use hats for the Laplace transform on \(\operatorname{Re}s=\eta>0\) and put \(\phi(s)=\mathbb E e^{-sB}\). Since \(|\phi(s)|\le\phi(\eta)<1\), all the convolutions converge absolutely in the exponential weight, even for the signed \(\nu\). Integration of \((b-t)_+\) yields \(\widehat z(s)=m/s-(1-\phi(s))/s^2\). Thus
\[
 \widehat V(s)-\frac{\kappa}{s^2}
       =\frac2m\frac{\widehat z(s)\widehat\nu(s)}{(1-\phi(s))^2}+E(s),
 \qquad |E(s)|\le\|g\|_\infty/\eta .                                         \tag{2}
\]

## 2. Exact queue transfer, with bounded time-domain error

Let \(A_j\) be the Poisson arrival epochs, independent of the marks, and \(I_j=\max(0,\max_{1\le i\le j}(A_i-S_{i-1}))\), \(I_0=0\). The formula is the service-clock identity for total idle time accumulated up to arrival \(j\), since just before that arrival the available prefix work is \(S_{j-1}\). Put \(I_\infty=\lim I_j\) and \(Z_j(t)=N(t-I_j)\), allowing \(j=\infty\). Let \(E_j=\{A_j>S_{j-1}\}\), containing the event of any strict record at \(j\). For small \(\theta>0\), independence gives
\[
  \Pr(A_j-S_{j-1}>u)\le C e^{-c j-\theta u},\qquad u\ge0:
\]
indeed the geometric base is
\(\mathbb E e^{\theta(A_1-A_0)}\mathbb E e^{-\theta B}<1\) by overload. This gives \(\Pr(E_j)\le Ce^{-cj}\) and an exponential tail for the final record index. The calendar time of the final record likewise has an exponential tail: split at index \(\lfloor\lambda t/2\rfloor\) and use the exponential upper tail of its arrival epoch.

Once the final idle period has ended, \(D(t)=Z_\infty(t)\), because service has accumulated exactly \(t-I_\infty\) and the marks are served in order. Both counts are at most \(\lfloor t\rfloor\). Thus the variances of \(D(t)\) and \(Z_\infty(t)\) differ by \(O((1+t)^2e^{-ct})\), a uniformly bounded error.

Condition \(Z_j(t)\) and \(Z_{j-1}(t)\) on the same first \(j\) arrival epochs and service marks. With \(x=t-S_j-I_\ell\) and \(\ell=j,j-1\), their conditional counts are deterministic if \(x<0\) (only the known prefix can contribute), and have the law of \(j+N'(x)\) if \(x\ge0\), for an independent renewal copy \(N'\). The conditional variances are \(V(t-S_j-I_\ell)\), since \(V\) was defined to be zero at negative times. Their conditional means minus \(t/m\) are bounded by \(C(1+j+S_j+I_j)\) from the bounded renewal-mean remainder in §1, and are equal off \(E_j\). Since \(B\) is bounded and \(I_j\le A_j\), Hölder and the third moment of \(A_j\), together with \(\Pr(E_j)\le Ce^{-cj}\), give
\[
 \left|\operatorname{Var}\big(\mathbb E[Z_j(t)\mid A_{\le j},B_{\le j}]\big)
      -\operatorname{Var}\big(\mathbb E[Z_{j-1}(t)\mid A_{\le j},B_{\le j}]\big)\right|
      \le C(j+1)^2 e^{-c'j}.
\]
Explicitly, subtract the deterministic \(t/m\), take the difference of squares inside expectation bounded by twice the square of the displayed bound on \(E_j\), and bound the difference of the squares of expectations by twice that bound in \(L^1\) times its expectation on \(E_j\). Both estimates are uniform in \(t\).

Since \(I_j\) is eventually \(I_\infty\) almost surely and all counts at fixed \(t\) are bounded, total variance and telescoping give
\[
 \operatorname{Var}D(t)= V(t)+
 \sum_{j\ge1}\mathbb E\!\left[V(t-S_j-I_j)-V(t-S_j-I_{j-1})\right]+R_0(t),
 \qquad \sup_{t\ge0}|R_0(t)|<\infty .                                      \tag{3}
\]
The series is absolutely convergent in every exponential weight, because the terms vanish off \(E_j\) and \(V(x)\le (1+x_+)^2\) for all \(x\). Also \(|V(x)-\kappa x_+|\le C\sqrt{1+x_+}\) for all \(x\), so subtracting the linear components in (3) and bounding the remaining terms by \(2C\sqrt{1+t}\Pr(E_j)\) gives \(\operatorname{Var}D(t)-\kappa t=O(\sqrt{1+t})\); the total linear-shift error is bounded by \(\kappa\sum_j\mathbb E(I_j-I_{j-1})=\kappa\mathbb EI_\infty\).

Taking the Laplace transform of (3) is justified by the same absolute bounds. Every shift is nonnegative and \(V\) is zero on the negative half-line. We obtain
\[
 \widehat{\operatorname{Var}D}(s)=L(s)\widehat V(s)+\widehat R_0(s),
 \quad
 L(s)=1+\sum_{j\ge1}\mathbb E\!\left[e^{-sS_j}
                      (e^{-sI_j}-e^{-sI_{j-1}})\right],
 \quad
 |\widehat R_0(s)|\le C/\eta,\quad |L(s)|\le C.                              \tag{4}
\]
Crucially the variance term in (3) was kept exactly. No uniform rate, or even boundedness, for the ordinary variance remainder was assumed.

## 3. Liouville resonances survive the random idle clock

Choose approximation pairs \(p,q\) with \(q\to\infty\), \(\epsilon=2\pi|q\alpha-p|\) tending to zero faster than any power of \(1/q\). Write \(\delta=2\pi(q\alpha-p)\), a signed number. Use
\[
 \omega=2\pi q-\frac{\delta}{3m},\qquad \eta=\epsilon^2,\qquad s=\eta+i\omega.
\]
Modulo the corresponding integer multiples of \(2\pi\), the phases \(\omega B\) are exactly
\(\theta(B)=\delta(\mathbf 1_{\{B=\alpha\}}-B/(3m))\). They have mean zero and are uniformly \(O(\epsilon)\). Expanding the exponential gives \(|1-\phi(s)|\asymp\epsilon^2\): the first-order imaginary term cancels, and the real part of \(1-\phi(s)\) is at least \(c\eta\) since \(B\ge1\).
The signed transform satisfies
\[
 \widehat\nu(s)
 =-i\mathbb E[(1-B/m)\theta(B)]+O(\epsilon^2)
 =-i\,\frac{\delta}{3m^2}(\mathbb EB^2-m\alpha)+O(\epsilon^2).
\]
Here \(\mathbb EB^2-m\alpha=(5-3\alpha)/3\ne0\). Thus \(|\widehat\nu(s)|\asymp\epsilon\), and \(|\widehat z(s)|\asymp1/|\omega|\) from its exact formula. In particular
\[
 \eta\left|\frac{\widehat z(s)\widehat\nu(s)}{(1-\phi(s))^2}\right|
        \ \ge\ \frac{c}{|\omega|\epsilon}.                                  \tag{5}
\]

The factor \(L(s)\) has a simple comparison at precisely these frequencies. Since \(B\in\{1,2,\alpha\}\), each \(|e^{-sB}-1|\le C\epsilon\), and all factors have modulus at most one. Telescoping their product yields \(|e^{-sS_j}-1|\le Cj\epsilon\). Therefore
\[
 \left|L(s)-\mathbb E e^{-sI_\infty}\right|
 \le \sum_{j\ge1} 2Cj\epsilon\,\Pr(E_j)=O(\epsilon).
\]
The total \(I_\infty\) from empty is exponential of rate \(a=\lambda p_\infty>0\), where \(p_\infty\) is the probability that the fresh busy period never empties. Indeed each busy period has independent service offspring with mixed Poisson\((\lambda B)\) law and supercritical mean; positive service times imply an infinite service tree is exactly an infinite busy period. The preceding idle intervals are iid \(\operatorname{Exp}(\lambda)\), independent of the busy-period outcomes by Poisson restart and the unused marks. There are geometric\((p_\infty)\) such intervals, including the final one. Thus \(\mathbb E e^{-sI_\infty}=a/(a+s)\), and \(|L(s)|\asymp1/|\omega|\) on the sequence, since \(\epsilon|\omega|\to0\).

Putting (2), (4), (5) together and using their uniform error bounds gives
\[
 \eta\left|\widehat{\operatorname{Var}D}(s)-\frac{\kappa}{s^2}\right|
 \ \ge\ \frac{c}{|\omega|^2\epsilon}-C .
\]
Indeed the other terms are \(L(s)E(s)\), \(\widehat R_0(s)\) and \((L(s)-1)\kappa/s^2\), all uniformly bounded after multiplication by \(\eta\). For the ordinary renewal variance use (2) and (5) alone, giving the stronger numerator \(c/(|\omega|\epsilon)\). If either time-domain remainder were \(O((1+t)^\beta)\), the left side would be \(O(1+\eta^{-\beta})=O(1+\epsilon^{-2\beta})\) by absolute integration, uniformly in the imaginary frequency. For each \(\beta<1/2\), the Liouville estimates contradict this. This proves the theorem.


## 4. The residual-time integrability question

For the same interrenewal law, take \(C=\mathbb EB^2/(2m)\). This is \(\lim_{t\to\infty}r(t)\) by the ordinary nonarithmetic key renewal theorem, since \(r=z*U\) and \(z\) is continuous and compactly supported. Along the frequencies of §3 its centered Laplace transform satisfies
\[
 \left|\widehat{r-C}(s)\right|
   =\left|\frac{\widehat z(s)}{1-\phi(s)}-\frac{C}{s}\right|
   \ \ge\ \frac{c}{|\omega|\epsilon^2}-\frac{C}{|s|}
   \longrightarrow\infty.
\]
Any integrable function on \([0,\infty)\) would have its Laplace transform bounded by its absolute integral throughout \(\operatorname{Re}s>0\). Thus \(r-C\notin L^1\), so in particular it is not directly Riemann integrable in the sense of Daley–Miyazawa (4a). Their §4 explicitly proposes finite third moment as sufficient for (4a); the present law has all moments and is nonlattice even allowing a translated lattice. This is consistent with convergence of the *signed* improper integral in their (4.13), and does not decide whether their separate stronger-rate condition \(A_0\) implies (4a).
