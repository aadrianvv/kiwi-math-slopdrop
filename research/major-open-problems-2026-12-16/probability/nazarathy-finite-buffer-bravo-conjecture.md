# The one-third departure-variance law in the critical finite-buffer GI/G/1 queue

**Theorem.** Give a work-conserving single-server FCFS queue room for at most \(K\) customers including the one in service. Offered interarrival times \(U\) and service durations \(V\) are independent i.i.d. streams, with the same positive mean, and both laws have all finite positive integer moments. Arrivals finding \(K\) customers are lost. Write \(c_a^2,c_s^2\) for the squared coefficients of variation of the streams. For each fixed \(K\), the long-time mean rate \(\lambda_K=\lim_{t\to\infty}\mathbb ED(t)/t\) and variance rate \(v_K=\lim_{t\to\infty}\operatorname{Var}D(t)/t\) of departures exist in stationarity and from an empty start. As \(K\to\infty\),
\[
 \frac{v_K}{\lambda_K}=\frac{c_a^2+c_s^2}{3}+O(K^{-1}).
\]
There is no nonlattice condition. Service completion, and any queued service beginning there, precede a simultaneous offered arrival. Service is sampled at its start, equivalently assigned independently to jobs in advance and not inspected by the discipline prior to service. Zero durations may be processed serially, with all immediately due completions at an arrival preceding the next simultaneous offered arrival.

This answers Nazarathy's [2011 Conjecture 1, printed p.388; precise K and time conventions p.386](https://people.smp.uq.edu.au/YoniNazarathy/pub/questa2011.pdf#page=4), including the stated \(O(1/K)\) error and all light-tailed laws (the all-moments class also includes lognormal and stretched Weibull). It is not an assertion for all finite-variance laws. The earlier EURANDOM preprint has a discrepant factor in the displayed conjecture; the published text is \(1/3\), as are its abstract, motivation, and simulations. Normalize time to \(\mathbb EU=\mathbb EV=1\); the ratio is unchanged. Henceforth \(a_2=\operatorname{Var}U=c_a^2,\ s_2=\operatorname{Var}V=c_s^2,\ \sigma^2=a_2+s_2\). If \(\sigma^2=0\), the synchronized deterministic unit streams from an empty start have deterministic counts. Even with an initial phase or residual, departure counts differ from \(t\) by a bounded amount once all clocks have unit steps (for example an empty-start stationary version is the uniform time shift of the synchronized cycle). Thus the assertion is trivial. Take \(\sigma^2>0\) and \(n=K-1\ge1\) in the estimates below.

## 1. Independent cycles and the residual-corrected queue

Use the epochs just before an offered arrival to an empty system which has been idle for a strictly positive interval. The initial empty arrival is also such a starting state. All remaining clocks of the current cycle are unused at each epoch, including the gap after the new arrival and its service. Take cycles from immediately before one such arrival, including its marks, to immediately before the next, excluding its marks. So cycles are i.i.d. even with arithmetic laws, and their durations \(T>0\) have one final idle interval \(I\), with no other interval of positive idle time. Instantaneous empty states at ties do not split a cycle. The same convention stops a process from any partial state at the first such epoch.

At fixed \(K\) these cycles have all moments, as do their numbers of arrivals and starts. Here is one direct proof also for fixed arbitrary finite initial residuals. There exist \(u_0>v_0>0\) with \(\mathbb P(U\ge u_0),\mathbb P(V\le v_0)>0\), since otherwise independent equal-mean \(U,V\) have \(U\le V\) a.s., forcing common determinism. Starting immediately before a new service mark is sampled, prescribe the next \(m\) starts to have duration \(\le v_0\) and the next \(m\) fresh arrival gaps to be \(\ge u_0\). These unrevealed marks are independent of the starting state (in particular the current arrival residual is already fixed). For \(m>K+2+mv_0/u_0\), the number initially present plus the arrivals possible by time \(mv_0\) is \(<m\). Thus positive idle must occur before \(m\) further starts: otherwise all starts occur within the busy sum of the prescribed short services, and would exceed the number of available jobs. There is a state-independent positive probability of this event for fixed \(K\); iterate at every \(m\)-th start to get a geometric tail for the number \(C\) of starts. An initial unfinished service contributes a fixed residual before the argument begins. For a nonnegative duration law \(Y\) of positive mean write
\[
 N_Y(t)=\max\{j:\ Y_1+\cdots+Y_j\le t\},\qquad
 {\mathbb P}(N_Y(t)\ge j)\le e^{h t}({\mathbb E}e^{-hY})^j \quad(h>0).
\]
In particular every moment of \(2+N_Y(t)\) of order \(r\) is bounded by \(C_r(1+t)^r\). The busy duration \(B\) is a marked sum of \(C\) service durations plus any first fixed residual; all moments follow from the geometric tail and Minkowski/Hölder over the individual terms. The number \(A\) of offered arrivals before regeneration is bounded by \(1+N_U(B)\) in the renewal stream after the initial residual: there are no further arrivals during the final idle interval, the terminating one being excluded. Its \(r\)-th moment is finite by splitting its tail according to \(B>\varepsilon j\), and using the displayed bound for \(N_U(\varepsilon j)\) with sufficiently small \(\varepsilon>0\); no independence from \(B\) is needed in this union bound. Finally \(T\) is the sum of the \(A\) revealed interarrival gaps and any initial residual. Minkowski/Hölder and the just-obtained moments of \(A\) of arbitrarily high order give all moments of \(T\). This makes all subsequent stopped calculations legitimate for each fixed \(K\). Renewal counts in bounded intervals are finite a.s. even with a zero atom.

Let \(Q\) be total occupancy, \(W=Q-\mathbf1_{\{\text{busy}\}}\) the number waiting, \(R_a\) the residual to the next offered arrival and \(R_s\) the residual of the current service, set to zero when idle. At a new arrival reveal its next gap \(U\) and at a new **service start** reveal its duration \(V\), independently of the past. At each reset the marks \(1-U,1-V\) are the respective increments of centered martingales \(M_a,M_s\). Exposure is in the serial order specified above. A reset is included before the stopping epoch based on the pre-mark state, so all optional mean and bracket identities at the stop have their usual predictable meaning. The equations for residuals and the waiting count are
\[
 A=t+M_a+R_a(t)-R_a(0),\quad
 C=t-I(t)+M_s+R_s(t)-R_s(0),\quad
 W(t)-W(0)=A-C-L,
\]
where \(L\) counts losses. Consequently
\[
 X=W-R_a+R_s,\qquad X(t)-X(0)=M_a-M_s+I(t)-L(t).                   \tag{1}
\]
At a reset let \(\xi\) denote the increment of \(M_a-M_s\): \(1-U\) at an arrival, \(V-1\) at a service start. The actual jump of \(X\) is \(\xi-1\) at a lost arrival and \(\xi\) otherwise. At a lost arrival \(X_-=n+R_s\). During the final idle interval \(X=-R_a\) increases linearly from \(-I\) to 0. Both endpoints of a complete cycle have \(W=R_a=R_s=X=0\); its completed departure count is \(C\).

## 2. Boundary estimates by convex strip tests

Constants below depend on the two distributions, and indexed constants also on the indicated moment, not on \(K\). We first allow a deterministic partial state with remaining arrival/service times \(a,s\) and \(X=x\); the calculation ends at the first regeneration. Write \(i_0=\mathbb E I,\ell_0=\mathbb E L\); by (1), \(\ell_0=x+i_0\). Take
\[
       H_0=1+a+s+|x|+i_0+\ell_0.
\]
If we start inside an idle period and its elapsed duration already certifies eventual regeneration at the next arrival, \(I=a\) and the following bounds are immediate; in all other cases \(I\) is the single final positive idle interval observed from this start.

A convex function \(f\) with \(0\le f'\le1\) provides a uniform strip test. For any given interval \(J\) of length \(b\), take \(f''\) constant of size \(1/(b+2m+1)\) on the \(m+1/2\) enlargement of \(J\), zero outside, and normalize \(f(0)=0\). Choose fixed \(m\) so the clock to be tested has \(\mathbb E[\xi^2;\ |\xi|\le m]>0\). The centered hypothetical jump from \(X_-\) to \(X_-+\xi\) has nonnegative conditional mean convex increment; when \(X_-\in J\) that mean is at least \(c/(b+1)\), by the integral Taylor remainder on \(|\xi|\le m\). Actual losses modify any jump by at most 1 in the \(f\)-increment. Idle contribution has magnitude at most \(I\), and the endpoint difference at most \(|x|\), since the end is zero. Therefore
\[
 \mathbb E\#\{\text{resets of the chosen variable clock with }X_-\in J\}
              \le C(b+1)(i_0+\ell_0+|x|).                        \tag{2}
\]
This uses only the chosen clock's nonzero variance; all other pure jump conditional contributions have the same sign.

We need strip estimates in **the actual customer count**, despite unbounded residuals. For either the upper layer at distance at most \(j\ge0\) from \(K\), or the lower layer at most \(j\) above 0, write \(A_j\) for the expected number of offered arrivals whose **prearrival** \(Q\) lies in that layer; \(S_j\) for the expected number of service starts whose total customer count at the start lies there. These quantities are increasing in \(j\). We prove
\[
                         A_j+S_j\le C(j+1) H_0.                  \tag{3}
\]
We give the interval comparisons explicitly. Set \(M_a(v)=2+N_U(v)\), \(M_s(u)=2+N_V(u)\) with fresh renewal sequences, independent of \(v=V\) and \(u=U\), respectively. Throughout a particular service of duration \(v\), the number of arrivals before its completion is dominated, conditional on its starting state and fresh \(V=v\), by \(M_a(v)\): there can be one initial residual arrival, then fresh gaps. Throughout a particular arrival gap of duration \(u\), the numbers of service starts and of completions are each dominated by \(M_s(u)\), conditional on the starting pre-mark state and fresh \(U=u\): one service may use an initial residual, then all durations are fresh, and idleness can only decrease the number possible. The added 2 covers both endpoints/first resets. A service start triggered by an arrival belongs to the gap starting there: its \(V\) is still fresh after the triggering arrival reveals \(U\). A service start from a preexisting queued customer at a tie belongs to the gap ending there. Conversely, for the comparison from a service start to arrivals, the start state includes any already revealed triggering gap; only arrivals *after that service starts in the serial order* are counted by the fresh-renewal bound. In a service, occupancy only increases; in an arrival gap, absent its starting arrival, it only decreases. Thus the presence of an arrival in either \(j\)-layer within a particular service implies the start of that service was in the \((j+M_a(v))\)-layer (for the lower layer \(j\) itself suffices). Likewise a service start in either layer implies the preceding arrival was in the \((j+M_s(u)+1)\)-layer. In these implications one may first use the actual respective event counts and then use domination by \(M_a,M_s\), as the resulting weights in the count are nondecreasing. The partial initial gap or partial service contributes at most \(C(1+a)\) starts or \(C(1+s)\) arrivals. Conditioning on each start/reset *before its new duration is seen* and summing consequently gives
\[
 S_j\le C(1+a)+\mathbb E[M_s(U)\,A_{j+M_s(U)+1}].
                                                                    \tag{4}
\]
The embedded expectation here is over a fresh \(U\) and fresh dominating renewal sequence, not over an actual stopping-conditioned \(U\). The same interpretation applies to the next and subsequent comparisons.

If \(a_2>0\), an arrival with \(R_s\le R\) in the layer has \(X_-=W+R_s\) in an interval of length at most \(j+R+2\) around the corresponding endpoint. Equation (2) bounds these by \(C_R(j+1)H_0\). An arrival with \(R_s>R\) occurs in a service of length \(V>R\) or in the initial partial service. The service interval comparison gives
\[
 A_j\le C_R(j+1)H_0+C(1+s)
             +\mathbb E[M_a(V)\mathbf1_{\{V>R\}}S_{j+M_a(V)}].
\]
Put \(D=\sup_{j\ge0} A_j/(j+1)\), finite at fixed \(K\) by §1. Equation (4) gives \(S_j\le C(1+a)+C(j+1)D\); substitution gives
\[
 D\le C'_R H_0 + C D\,\mathbb E[M_a(V)(M_a(V)+1);V>R].
\]
Take a fixed \(R\) large to absorb, since the final expectation tends to zero by the renewal-count moment estimate. This proves (3). If \(a_2=0<s_2\), fresh gaps all equal one. At a service start, prior to that reset, \(R_s=0\) and \(W\) is the actual count \(Q\) there (any coincident due completion is already processed). After the initial gap all starts have \(R_a\le1\), so (2) with the service clock bounds their expected \(j\)-layer count by \(C(j+1)H_0\); the initial gap gives \(C(1+a)\). For the arrival count use the service interval comparison without a tail cutoff for arrivals whose prearrival server is busy, and separately charge every included prearrival-empty arrival to the service it triggers: \(A_j\le C(1+s)+\mathbb E[M_a(V)S_{j+M_a(V)}]+S_{j+1}\). The separate charge is one per start, independent of its new duration as a bound; the prearrival count is zero and triggered start count is one. In particular at a zero-idle tie this charge does not enter the conditional fresh-renewal comparison for that service. This proves (3) also in this case.

Still conditional on the starting state, the idle duration is contained either in the initial residual gap of size \(a\), or in a gap \(U\) starting at an offered arrival with prearrival count at most \(M_s(U)\): all those customers must complete before idle. Repeating the conditioning in (4), for every \(p\ge1\),
\[
 \mathbb E I^p\le a^p+C_p H_0,\quad
 i_0\le R+a+C H_0\,\mathbb E[U(M_s(U)+1);U>R].                   \tag{5}
\]
For the second inequality only fresh gaps \(U>R\) can contribute to \(I>R\); the \(R\) and \(a\) cover the other cases. As \(H_0\le 1+a+s+2|x|+2i_0\), choosing \(R\) fixed large absorbs \(i_0\). It follows that \(H_0\le C(1+a+s+|x|)\le C(K+a+s)\). In a **complete** cycle, \(H_0=1+2i_0=O(1)\) and \(i_0\ge\mathbb E(U-V)_+>0\) by the event of no arrival before completion of the first service.

For losses use the upper layer in (3). For \(H_p=\sum_{\rm losses}(1+R_s)^p\), a loss cannot trigger a service: the prearrival server is already busy. All losses therefore occur after the relevant service begins in the serial order, including arrivals coinciding with a start for a previously queued job. For a service with duration \(V\), they are among its \(M_a(V)\) possible later arrivals; its start count is at least \(K-M_a(V)\), and its residual never exceeds \(V\). No extra \(+1\) is needed in this upper layer, since the start count includes any triggering customer and between then and the loss only subsequent arrivals can raise it. Thus
\[
 \mathbb E H_p\le C_p(1+s)^{p+1}
             +\mathbb E[(1+V)^p M_a(V)S_{M_a(V)}]
       \le C_p((1+s)^{p+1}+H_0).                               \tag{6}
\]
In a complete cycle \(\mathbb E H_p+\mathbb E I^p=O(1)\) for each fixed \(p\ge1\), with a constant depending on \(p\). Also \(\mathbb E H_p^2=O(K)\): expand the square chronologically, and after each loss condition on the post-loss state with \(R_a=U\) fresh and \(R_s\) unchanged. Equations (5)–(6) bound the remaining expected \(H_p\) by \(C_p(K+U+(1+R_s)^{p+1})\). Multiplying by the current \((1+R_s)^p\) and summing uses the complete-cycle bounds on \(\mathbb E H_p,\mathbb E H_{2p+1}\); the factor \(U\) has mean one independent of eligibility at that loss. The diagonal term is \(\mathbb E H_{2p}=O_p(1)\).

A quadratic stopped identity from (1) gives, with the same partial-state notation,
\[
 \sigma^2\mathbb ET=-x^2+a_2a+s_2s+s_2i_0+
                 (2n-1)\ell_0+\mathbb EI^2+
                       2\mathbb E\sum_{\rm losses}R_s.             \tag{7}
\]
Indeed the pure jump second moments give \(a_2\mathbb EA+s_2\mathbb EC\); subtracting 1 at a loss changes the quadratic increment by \(-2n-2R_s-2\xi+1\), and the term in \(\xi\) averages to zero by predictable loss. Idle changes \(X^2\) by \(-I^2\). Finally \(\mathbb EA=\mathbb ET-a\) and \(\mathbb EC=\mathbb E(T-I)-s\) from the residual identities. In a complete cycle \(x=a=s=0,\ell_0=i_0\); (5)–(7) then show \(\mathbb ET\asymp K\). For an arbitrary partial state, drop the negative \(-x^2\) in (7) and use (5)–(6) to get \(\mathbb ET\le C K^2(1+a^2+s^2)\). In a full cycle
\[
 \mathbb E\int_0^T(R_a^2+R_s^2)\,dt
 \le \tfrac13\mathbb E\!\left[\sum_{\rm arrivals}U^3+\sum_{\rm starts}V^3\right]
 =O(\mathbb ET)
\]
by fresh marks. Integrating the conditional remaining-time bound and \(T^2=2\int_0^T(T-t)dt\) yields \(\mathbb ET^2=O(K^3)\). This explains how fixed-\(K\) fluctuation estimates can be applied without interchanging a diffusion limit and an infinite-time variance.

## 3. Weak uniform occupancy moments and the variance corrector

For every bounded Lipschitz \(g\) on \(\mathbb R\), write \(\bar g=\int_0^1 g(y)\,dy\). We show in a complete cycle
\[
 \frac{\mathbb E\sum_{\rm arrivals}g(X_-/n)}{\mathbb ET}
       =\bar g+O(K^{-1}),\qquad
 \frac{\mathbb E\sum_{\rm starts}g(X_-/n)}{\mathbb ET}
       =\bar g+O(K^{-1}).                                     \tag{8}
\]
First compare reset counts to time integration. For \(\theta(X)=g(X/n)-\bar g\), use \(dA-dt=dM_a+dR_a\), and \(dC-d(t-I)=dM_s+dR_s\). The martingale terms have zero mean. Integration by parts with the residuals, which vanish at both endpoints, bounds the difference between each event expectation and its respective time integral expectation by
\[
 \frac{\operatorname{Lip}(g)}n\,
 \mathbb E\left[\sum_{\rm resets}(R_a+R_s)_{\rm after}\,|\Delta X|
                  +\int_{\rm idle}(R_a+R_s)\,dt\right]
   =O(\mathbb ET/n)=O(1).
\]
Here include post-reset residuals in the jump product (the exact convention follows by the term \(\Delta R\,\Delta\theta\)). At an arrival the fresh \(U\) has bounded second moment and the other residual \(R_s\) is already known; at a service start the roles reverse. The required first or higher pre-reset residual moment sums are \(O_r(\mathbb ET)\): charge arrivals inside a service with residual to \(V^r M_a(V)\), and starts within an arrival gap to \(U^r M_s(U)\), by the same interval domination and fresh conditioning as in §2. Other-clock residuals at a coincident reset are covered by the specified serial allocation (residual zero at the end of a gap/old service if its resetting event has not yet happened). Finally the idle integral is \(I^2/2\). The two time integrals differ by a bounded function integrated over idle time, with expectation \(O(1)\).

Choose \(\psi''=g-\bar g,\ \psi'(0)=0\), so \(\psi'(1)=0\), and apply \(f(x)=n^2\psi(x/n)\) to (1) over the complete cycle. Pure martingale jump Taylor remainders are \(O_g(|\xi|^3/n)\), which sum in expectation to \(O(\mathbb ET/n)\). The pure linear terms have zero expectation. At a loss \(X_-=n+R_s\), the difference from the pure jump increment is bounded by \(C_g(1+R_s+|\xi|)\): \(f'(n)=0\) and \(f'\) is globally Lipschitz. Its total expectation is \(O(1)\) by (6). Idle contributes \(O(\mathbb EI^2)=O(1)\) using \(f'(0)=0\). Endpoint difference is zero. Thus the sum of the hypothetical quadratic terms equals \(O(1)\) in expectation, namely
\[
 a_2\,\mathbb E\sum_{\rm arrivals}\theta(X_-)
           +s_2\,\mathbb E\sum_{\rm starts}\theta(X_-)=O(1).
\]
Substitute the event-to-time comparisons, use \(\sigma^2>0\), and obtain \(\mathbb E\int_0^T\theta(X)\,dt=O(1)\). Each event sum of \(\theta\) is also \(O(1)\), giving (8). In (8) we may take \(g(y)=y^2\) or \(g(y)=(1-y)^2\), first clipping \(y\) into \([0,1]\) to make \(g\) bounded Lipschitz, then removing the clipping at a cost \(O(\mathbb ET/n)\) in each sum. Indeed the distance from \(X\) to \([0,n]\) is at most \(R_a+R_s\) since \(0\le W\le n\) at ordinary states; at a service-start pre-substep \(W\le K=n+1\) before its new service is assigned, so adding 1 makes this bound valid at all resets. The stated residual moment estimates apply, and the two integrals \(\bar g\) are both \(1/3\).

Now use the exact quadratic \(F(x)=x-x^2/(2n)\) rather than solve a queue-dependent Poisson equation. Let \(M_F=\sum_{\rm resets}(1-X_-/n)\xi\) over the complete cycle, and \(\nu=\sigma^2/(2n)\). Applying \(F\) to (1) yields
\[
 I=-M_F+\nu T+E,\qquad
 2n E=\sum_{\rm resets}\xi^2-\sigma^2 T-I^2
                    -2\sum_{\rm losses}(R_s+\xi-1/2).            \tag{9}
\]
For instance at a loss the change relative to the pure jump is \((R_s+\xi-1/2)/n\); over idle time the change is \(I+I^2/(2n)\). The square sum decomposes as
\[
 \sum\xi^2-\sigma^2 T=\sum_{\rm resets}(\xi^2-\mathbb E_-\xi^2)
                            +a_2 M_a+s_2 M_s-s_2 I,
\]
using the endpoint residual equations; the first three terms on the right are centered martingales with second moments \(O(\mathbb ET)\). The loss-only centered \(\xi\)-sum has second moment \(a_2\mathbb E L=O(1)\). Complete-cycle (5)–(6) now give
\[
                    |\mathbb EE|=O(K^{-1}),\qquad
                    \mathbb E E^2=O(K^{-1}).
\]
Because \(C=T-I+M_s\), its mean rate in renewal cycles is
\(\lambda_K=\mathbb EC/\mathbb ET=1-\nu-\mathbb EE/\mathbb ET=1+O(K^{-1})\).
The true cycle fluctuation has the decomposition
\[
 C-\lambda_K T = M_s+M_F-\Big(E-\frac{\mathbb EE}{\mathbb ET}T\Big).
\]
The bracketed term has second moment \(O(1/K)\) by \(\mathbb ET^2=O(K^3)\). By predictable isometry and (8),
\[
 \begin{split}
 \mathbb E(M_s+M_F)^2
 &=a_2\mathbb E\sum_{\rm arrivals}(1-X_-/n)^2
       +s_2\mathbb E\sum_{\rm starts}(X_-/n)^2\\
 &=(\sigma^2/3)\mathbb ET+O(1).
 \end{split}
\]
Cauchy–Schwarz gives at most \(O(1)\) change in the cycle second moment upon adding the bracketed error, because \(\mathbb ET=O(K)\). Dividing by \(\mathbb ET\) proves that the renewal-reward variance rate is \(\sigma^2/3+O(1/K)\).

## 4. Long-time variance and exact source scope

For fixed \(K\) the cycle variance rate just computed is the actual limit \(\lim_{t\to\infty}\operatorname{Var}D(t)/t\), not just a weak CLT coefficient. For clarity, let \(J(t)\) be the first cycle whose ending time exceeds \(t\); inclusion of cycle \(i\) in the full sum through \(J(t)\) is determined by past cycles. Thus the centered sum of \(C_i-\lambda_K T_i\) through \(J(t)\) has mean zero and second moment \(\mathbb EJ(t)\mathbb E(C-\lambda_K T)^2\). The difference from the actual centered count is bounded by \(C_{J(t)}+\lambda_K T_{J(t)}\). This has bounded second moments uniformly in \(t\) at fixed \(K\): the renewal measure has uniformly bounded mass on unit intervals by stopping at first entry into each interval and using the renewal count over the subsequent unit interval, and
\(\mathbb E[(C+T)^2;\ T>u]=O((1+u)^{-3})\) by the fixed-\(K\) moment bounds. Integrate this tail quantity against the renewal measure by conditioning on the beginning time of the crossing cycle. Wald's identity for the duration sum then gives \(\mathbb EJ(t)=(t+O(1))/\mathbb ET\) using the bounded mean overshoot. This proves the claimed fixed-\(K\) variance limit and the mean limit, with the same argument after a delayed first cycle. The stationary regenerative start is obtained by time-biasing a cycle and choosing a uniform time inside it, so its initial residual cycle also has the requisite moments. An initial empty start can use the first offered arrival, delaying by its initial gap if necessary. Restoration of the common mean rescales both mean and variance rates equally. In the published order \(t\to\infty\) first, division by \(\lambda_K=1+O(1/K)\) now proves Conjecture 1 exactly.

**Closest prior.** Nazarathy–Weiss [finite birth–death departure theorem, 2008](https://doi.org/10.1007/s11134-008-9079-4) treats exponential (and more general Markov birth–death) queues. Al Hanbali–Mandjes–Nazarathy–Whitt [2011](https://www.columbia.edu/~ww2040/AMNW2011.pdf) treat the different infinite-buffer critical case with factor \(1-2/\pi\); Nazarathy–Palmowski [2022](https://doi.org/10.1007/s11134-022-09858-4) is also infinite-buffer. The statement after Conjecture 1 and §5 of the original anticipate a local-time/diffusion connection but do not prove a uniform-in-\(K\) infinite-time estimate. Daley–van Leeuwaarden–Nazarathy [2015](https://arxiv.org/abs/1308.0933) treat a finite-buffer Markovian many-server regime. The 2026 primary [*Second order properties of thinned counts in finite birth–death processes*](https://doi.org/10.1007/s11134-026-09974-5) still explicitly describes the general renewal finite-buffer factor as conjectured and numerically tested. These are bounded priority checks; no minimal moment threshold is asserted here.
