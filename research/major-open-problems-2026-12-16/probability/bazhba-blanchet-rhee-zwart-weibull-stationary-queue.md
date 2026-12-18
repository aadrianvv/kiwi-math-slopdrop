# Stationary logarithmic Weibull tails for the FCFS GI/GI/d queue

Let the independent iid interarrival times \(A\) and service requirements \(S\) satisfy Bazhba–Blanchet–Rhee–Zwart's Assumptions 2.1–2.2: \(A\ge0\), \(0<\mathbb EA<\infty\), \(A\) has a finite positive exponential moment, \(\mathbb ES=1\), and
\[
 \mathbb P(S\ge x)=e^{-H(x)},\qquad H(x)=L(x)x^\alpha,\quad
 0<\alpha<1,\quad L\text{ slowly varying},\quad H(x)/x\text{ eventually nonincreasing}.
\]
Use the FCFS queue with \(d\) unit-speed servers, \(0<\lambda=1/\mathbb EA<d\). Write \(Q_\pi\) for stationary queue length at an ordinary time (including or excluding the at most \(d\) in service), \(D_\pi\) for stationary waiting time at an arrival, and \(W_\pi\) for virtual waiting time at an ordinary stationary time. Set
\[
                      c_Q=\min_{\ell\in\mathbb Z,\ 0\le\ell<\lambda}
                                       \frac{d-\ell}{(\lambda-\ell)^\alpha}.
\]
Then
\[
 \boxed{\displaystyle
 \lim_{n\to\infty}\frac{\log\mathbb P(Q_\pi>n)}{H(n)}=-c_Q,\qquad
 \lim_{x\to\infty}\frac{\log\mathbb P(D_\pi>x)}{H(x)}
 =\lim_{x\to\infty}\frac{\log\mathbb P(W_\pi>x)}{H(x)}=-\lambda^\alpha c_Q.}
                                                                    \tag{1}
\]
For service mean \(b\) rather than one, the normalized parameters are obtained by dividing time lengths by \(b\) and using arrival rate \(\rho=\lambda b\) and normalized tail \(H(bx)\). No quotient-one tail asymptotic or conditional-path concentration is asserted.

**Exact prior.** M. Bazhba, J. Blanchet, C.-H. Rhee and B. Zwart, *Queue length asymptotics for the multiple-server queue with heavy-tailed Weibull service times*, Queueing Syst. 93 (2019), 195–226, [Theorem 3.1 and the stationary conjecture on printed pp. 204–205](https://ir.cwi.nl/pub/28996/28996.pdf#page=10), prove the empty-start transient logarithmic queue length and conjecture the stationary coefficient \(c_Q\), motivating it by a hoped-for interchange of limits. At integer \(\lambda\), the term \(\ell=\lambda\) in their displayed informal minimum is read as \(+\infty\), so \(0\le\ell<\lambda\). We prove that the stationary logarithmic exponent equals their large-\(\gamma\) transient logarithmic exponent on the same assumptions; the literal fixed-\(n\) inner limit of empty-start deterministic-time probabilities is not claimed without a nonlattice or phase-averaging convention. For \(d=2,1<\lambda<2\), the waiting coefficient \(\lambda^\alpha c_Q=\min\{2,(\lambda/(\lambda-1))^\alpha\}\) gives the logarithmic component of [Foss 2009 §1(ii)](https://arxiv.org/pdf/0909.0462#page=4), not a full equivalent as asked there. It is distinct from the earlier regularly varying or half-loaded exact asymptotics. Targeted searches found the BBRZ conjecture and transient theorem, not a prior proof of the exact stationary Weibull logarithmic coefficient.

## 1. A Weibull-speed return to a bounded workload set

Let \(w_1\le\cdots\le w_d\) be the Kiefer–Wolfowitz prearrival workloads and \(M=w_d\). One step adds \(S\) to \(w_1\), subtracts the independent following \(A\) from each coordinate with truncation at zero, then sorts. Replace \(H\) for estimates by a smooth equivalent \(h\sim H\) with \(h'(x)\sim\alpha h(x)/x\) and \(h''(x)\sim\alpha(\alpha-1)h(x)/x^2\), by Bingham–Goldie–Teugels, *Regular Variation*, Theorem 1.8.2 (smooth variation). Extend it linearly below a sufficiently large cutoff using the tangent slope and subtract its new value at zero. Then \(h(0)=0\), \(h'\) is positive nonincreasing, and the same asymptotics hold. In particular \(h\) is subadditive.

For \(0<\theta<1\), put \(f_\theta(w)=e^{\theta h(w)}\) and \(V_\theta(w)=\sum_i f_\theta(w_i)\). The derivative \(f_\theta'\) is eventually increasing to infinity, since \((h')^2\) dominates \(|h''|\). For \(Y=S-A\) and \(Y=-A\), the expansion
\[
             \mathbb E[f_\theta((w+Y)^+)-f_\theta(w)]
                          \sim f_\theta'(w)\,\mathbb EY
\]
is understood as convergence of the ratio to \(\mathbb E Y\), including when it is zero. For bounded shifts the derivative ratio tends to one. For all downward shifts at sufficiently large \(w\), the ratio of the difference to \(f_\theta'(w)\) in absolute value is bounded by \(|Y|\), because the derivative's eventual monotonicity and divergence also bound its earlier compact values. For upward shifts \(y\ge0\), subadditivity of \(h\) and nonincrease of \(h'\) give \(f_\theta'(w+y)/f_\theta'(w)\le e^{\theta h(y)}\). The resulting bound \(S e^{\theta h(S)}\) is integrable since \(h\sim H\) and \(\theta<1\). This proves the expansion even for arbitrarily large gaps or services.

Put \(a=\mathbb EA\). When \(w_1\) is large, the first-coordinate drift is at most \((1-a+\varepsilon)f_\theta'(w_1)\), and all others at most \(-(a-\varepsilon)f_\theta'(w_i)\). Using the monotonicity of \(f_\theta'\), choose \(\varepsilon,c>0\) small enough that \(1-a+\varepsilon-(d-1)(a-\varepsilon-c)<0\), by \(da>1\); this retains at least \(-c f_\theta'(M)\) drift. If \(w_1\) stays bounded and \(M\) is large, the first-coordinate positive drift stays bounded, all decrements are nonpositive, and the largest coordinate again has drift at most \(-(a-\varepsilon)f_\theta'(M)\). Thus for constants \(c,b>0\) and a bounded workload set \(C=\{M\le R\}\),
\[
               P V_\theta-V_\theta\le -c f_\theta'(M)+b\mathbf1_C .
                                                                    \tag{2}
\]
For \(d=1\), the same inequality follows directly from the first-coordinate expansion since \(a>1\).

Take two fixed \(0<\theta_1<\theta_2<1\) and a common sufficiently large \(C\). For any stationary law \(\pi\), apply stationarity to \(V_{\theta_2}\wedge N\). Where \(V_{\theta_2}\le N\), the truncated drift is bounded by the right side of (2); elsewhere it is nonpositive. Monotone convergence gives \(\mathbb E_\pi f'_{\theta_2}(M)<\infty\), hence \(\mathbb E_\pi V_{\theta_1}<\infty\) since \(h'\) is regularly varying and \(e^{(\theta_2-\theta_1)h}\) dominates its inverse. Existence also follows directly if desired: (2) and the Feller Kiefer–Wolfowitz map give tight Cesàro laws, hence an invariant law; the usual monotone backward iteration from the empty system is bounded in distribution by such a law and yields the stationary causal workload sequence.

Now use \(V=V_{\theta_1}\). For \(\tau_C=\inf\{i\ge0:W_i\in C\}\) and \(\tau_n=\inf\{i\ge0:M_i\ge n\}\), optional stopping of \(V\) until \(C\) or the high maximum gives
\(\mathbb P_w(\tau_n\le n,\tau_n<\tau_C)\le V(w)e^{-\theta_1 h(n)}\).
On \(C^c\cap\{M<n\}\), the relative drift satisfies \(PV\le(1-c' h'(n))V\), since \(V\le d f_{\theta_1}(M)\) and \(h'\) is nonincreasing. Iterating with survival in that set and using \(V\ge1\) gives \(\mathbb P_w(\tau_C\wedge\tau_n>n)\le V(w)e^{-c'nh'(n)}\). Initial states already above level \(n\) are covered by the first bound (its right side is at least one), and initial states in \(C\) have \(\tau_C=0\). Since \(nh'(n)\sim\alpha H(n)\), integrating proves
\[
                       \mathbb P_\pi(\tau_C>n)\le C_1e^{-c_1H(n)}
                       \quad(n\text{ large}).                       \tag{3}
\]
This needs no regeneration at zero and works with bounded or deterministic interarrival times.

## 2. Transient waiting from the BBRZ transient queue-length theorem

Write \(D_j^{(0)}\) for the \(j\)-step prearrival waiting time starting with empty prearrival workloads; it has the law of the delay at the \((j+1)\)-st arrival of the ordinary empty renewal queue (the first arrival sees empty). Let \(W^{(0)}(T)\) be its virtual waiting time just after all arrivals at deterministic time \(T\), \(Q^{(0)}\) the queue length, and \(N(T,T+y]\) the arrival count on that interval. FCFS implies the following pathwise comparisons: if \(W^{(0)}(T)>y\), no arrival in \((T,T+y]\) has started service by \(T+y\); if \(W^{(0)}(T)\le y\), every job present by \(T\) has started by \(T+y\). Thus on the first event \(Q^{(0)}(T+y)\ge N(T,T+y]\), and on the second it is at most \(N(T,T+y]+d\), whether the paper's convention includes the jobs in service or not. These comparisons do not use independence between arrivals in the comparison interval and the waiting time. Ties at arrival times can be ordered in arrival sequence; the hypothetical arrival defining virtual waiting is appended after real arrivals at \(T\).

For any fixed positive linear times on scale \(x\), renewal counts fluctuate by more than a fixed positive times \(x\) with probability \(e^{-c x}\), using the Chernoff bounds for sums of the iid gaps and their finite positive exponential moment. Subtract two such counts to apply the same assertion to \(N(T,T+y]\) when \(T\) and \(y\) are both of order \(x\). This remains true if endpoints change by \(O(1)\). The \((j+1)\)-st arrival time, for \(j=\lfloor\lambda L_0 x\rfloor\), likewise lies in \([ (L_0-\epsilon/2)x,(L_0+\epsilon/2)x]\) with exponentially high probability.

BBRZ Theorem 3.1 gives \(H(n)^{-1}\log\mathbb P(Q^{(0)}(\gamma n)>n)\to-c_Q\) for every fixed sufficiently large \(\gamma\). In their (3.2) the first group of terms is eventually empty for noninteger \(\lambda\); for integer \(\lambda\) its \(k=\lambda\) term tends to infinity since \(d>\lambda\), and all others eventually disappear. The second group stabilizes at the displayed \(c_Q\). For \(L_0\) sufficiently large, the following comparison times all use this saturated regime.

For the upper comparison take \(y_-=(1-2\epsilon)x\), \(n_-=\lfloor(\lambda-\epsilon)y_-\rfloor\), and \(T_+=\gamma_- n_--y_-\) with the fixed \(\gamma_-\) chosen to give \(T_+=(L_0+\epsilon)x+O(1)\). If \(D_j^{(0)}>x\) and the arrival clock lies in its stated band, \(W^{(0)}(T_+)>y_-\): the workload minimum never drops faster than physical time and does not drop at arrivals. Except on an exponentially unlikely count event, \(N(T_+,T_++y_-]>n_-\), so the relevant BBRZ event is exactly \(Q^{(0)}(\gamma_-n_-)>n_-\). For the lower comparison take \(y_+=(1+2\epsilon)x\), \(n_+=\lceil(\lambda+\epsilon)y_+\rceil+d\), and \(T_-=\gamma_+n_+-y_+\) with fixed \(\gamma_+\) giving \(T_-=(L_0-\epsilon)x+O(1)\). Except on the exponential count event, \(Q^{(0)}(\gamma_+ n_+)>n_+\) implies \(W^{(0)}(T_-)>y_+\), and the same drift comparison gets \(D_j^{(0)}>x\) on the arrival-clock band. For example choose \(\gamma_-=(L_0+1-\epsilon)/[(\lambda-\epsilon)(1-2\epsilon)]\) and \(\gamma_+=(L_0+1+\epsilon)/[(\lambda+\epsilon)(1+2\epsilon)]\). This explicitly aligns integer queue thresholds with the fixed-time-ratio theorem, without assuming monotonicity of queue length in time.

By regular variation \(H(n_\pm)/H(x)\to[(\lambda\pm\epsilon)(1\pm2\epsilon)]^\alpha\). The exponential errors are negligible since \(H(x)=o(x)\), so sending \(\epsilon\downarrow0\) gives
\[
   \lim_{x\to\infty}\frac{\log\mathbb P(D^{(0)}_{\lfloor\lambda L_0x\rfloor}>x)}
                            {H(x)}
                              =-\lambda^\alpha c_Q                  \tag{4}
\]
for each sufficiently large fixed \(L_0\).

## 3. Interchanging the stationary limit, and ordinary versus arrival times

The Kiefer–Wolfowitz recursion preserves coordinatewise order; moreover if two sorted vectors differ by at most \(R\) coordinatewise, with one dominating the other, their next vectors under the same input obey the same bound. This follows by attaching the identical service at the smallest coordinate, subtracting a common time and taking positive parts, then sorting.

Over the last \(j=\lfloor\lambda L_0x\rfloor\) arrival steps of the stationary queue, the fresh empty workload at the left endpoint lies below the stationary one. If the stationary chain hits \(C\) within those steps, at the hit time the difference to the same empty-start path is at most \(R\); it stays at most \(R\) thereafter. Consequently
\[
 \mathbb P(D^{(0)}_j>x)\ \le\ \mathbb P(D_\pi>x)\
 \le\ \mathbb P(D^{(0)}_j>x-R)+C_1e^{-c_1H(j)}.                       \tag{5}
\]
The compact-hit failure here is a stationary path event; stationarity shifts it to a forward interval to which (3) applies. No conditioning of the future on a selected hit is used; the successful-hit comparison is pathwise. Choose \(L_0\) so large that \(c_1(\lambda L_0)^\alpha>\lambda^\alpha c_Q\). The lower bound in (5) uses (4). For the upper, replace \(x-R\) by \((1-\delta)x\) and use (4) at scale \((1-\delta)x\) with horizon constant \(L_0/(1-\delta)\); then send \(\delta\downarrow0\). This proves the arrival-stationary delay rate.

For ordinary stationary time use renewal Palm inversion: under the arrival-stationary law, integrate ages \(u\in[0,A]\) in the following gap and divide by \(\mathbb E A\). Here \(A\) is independent of the prearrival delay \(D_\pi\) and current service. Let \(D^+\) be the prearrival delay at the next arrival, which has law \(D_\pi\) under the arrival-stationary measure but is not independent of \(A\). Throughout the gap,
\[
                       D^+\le W(u)\le D^+ + A,\qquad
                       W(u)\ge D_\pi-A .
\]
The first inequalities follow by linear workload countdown to the next arrival, and the last because the current arrival cannot decrease the workload minimum. For the upper ordinary-time tail, split \(A\) at \(\epsilon x\), getting a bound \((\epsilon x/\mathbb EA)\mathbb P(D_\pi>(1-\epsilon)x)+\mathbb E[A;A>\epsilon x]/\mathbb EA\). The latter is exponentially small. For the lower choose a finite interval \(0<a_0\le A\le a_1\) of positive probability and use independence from \(D_\pi\) to bound below by a positive constant times \(\mathbb P(D_\pi>x+a_1)\). Therefore the virtual waiting rate agrees with the arrival one.

Finally apply the pathwise FCFS count comparison of §2 between time \(-y\) and 0 to the stationary process. Stationary renewal counts concentrate exponentially on a scale \(y\), since the equilibrium forward residual has a finite positive exponential moment and gaps after it are iid. With \(y=n/(\lambda+\epsilon)\), \(W_\pi(-y)\le y\) implies \(Q_\pi(0)\le N(-y,0]+d\), and the latter count exceeds \(n\) only with exponentially small probability. With \(y=n/(\lambda-\epsilon)\), \(W_\pi(-y)>y\) implies \(Q_\pi(0)\ge N(-y,0]\), which falls to \(n\) with exponentially small probability. These give the two logarithmic queue-length bounds from the virtual waiting rate, and regular variation followed by \(\epsilon\downarrow0\) gives \(-c_Q\). All stages of (1) are therefore in their actual stationary regimes.