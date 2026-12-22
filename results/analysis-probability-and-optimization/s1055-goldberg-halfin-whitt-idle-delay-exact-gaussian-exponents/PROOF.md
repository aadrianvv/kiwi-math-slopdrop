# The exact idle and high-staffing delay exponents for general-service Halfin–Whitt queues

Research draft, 18 December 2026. Targeted internal proof and literature audit completed 22 December 2026; see S1055 in the review ledger. No external refereeing.

## 1. Original targets and statement

[Goldberg, *On the steady-state probability of delay and large negative deviations for the \(GI/GI/n\) queue in the Halfin–Whitt regime*](https://arxiv.org/pdf/1307.0241#page=3), Observation 1(i),(iii) and Question 1, asks about the two Gaussian logarithmic limits known in special cases. [Section 9, p. 31](https://people.orie.cornell.edu/dag369/ftp/Goldberg_GGN_ProbWait_NegDev_HW.pdf#page=31), specifically asks whether the limiting large-staffing delay coefficient and large-idleness coefficient coincide beyond the explicit examples. We establish both exact limits and their equality for the general-service class of Aghajani–Ramanan's stationary-interchange theorem.

Consider the FCFS \(GI/GI/n\) queue **without abandonment**. Normalize service mean to 1 and take arrival rate \(\lambda_n=n-\beta\sqrt n\) for fixed \(\beta>0\) (for sufficiently large \(n\)). Let \(a\) be the variance of the mean-one base renewal interarrival, and \(S(t)=\mathbb P(\mathrm{service}>t)\), \(g=-S'\). Impose precisely Assumptions I–III of [Aghajani–Ramanan, *The limit of stationary distributions of many-server queues in the Halfin–Whitt regime*](https://arxiv.org/pdf/1610.01118#page=6), for Theorem 2.2: the fixed mean-one base interarrivals are nonlattice, have unbounded support and finite \(2+\epsilon\) moment, and the unit-mean service law has the differentiability, bounded \(C^1\) hazard, service moment and weak derivative tail conditions there. Their Assumption III implies in particular a finite third service moment. These conditions include, for example, the lognormal, Gamma laws of shape at least 3, and the indicated Lomax laws in their Remark 2.4; they do not require phase-type service.

Let \(X_\beta\) denote the one-dimensional stationary total coordinate of the limiting diffusion, so \((Q^n_\beta(\infty)-n)/\sqrt n\Rightarrow X_\beta\). The law of \(X_\beta\) has no atoms. Put
\[
 p_\beta=\mathbb P(X_\beta\ge0),\qquad F_{\rm idle,\beta}(x)=\mathbb P(X_\beta<-x),\qquad
 v=1+(a-1)\int_0^\infty S(u)^2\,du .
\]
Then for every fixed \(\beta_0>0\),
\[
 \boxed{\displaystyle
 \lim_{x\to\infty}x^{-2}\log F_{\rm idle,\beta_0}(x)
 =\lim_{\beta\to\infty}\beta^{-2}\log p_\beta=-\frac{1}{2v}.}
 \tag{1}
\]
The queue-size limit precedes either outer limit. Nothing here asserts the small-staffing limit in Observation 1(ii), a uniform large-\(n\)/deviation limit, or new queue stationary interchange.

## 2. The finite-window diffusion and its stationary Gaussian comparison

Start the Aghajani–Ramanan diffusion at its invariant law, independently of the future Brownian motion and white noise, as in Definition 3.6 of [*Ergodicity of an SPDE associated with a many-server queue*](https://arxiv.org/pdf/1512.02929#page=28). Their state \((X_0,Z_0)\) belongs to \(\mathbb R\times H^1(0,\infty)\) and \(Z_0(0)=X_0\wedge0\). By Lemma 3.3, the continuous representative of \(Z_0\) has supremum at most a constant times its \(H^1\) norm, and \(Z_0(t)\to0\) at infinity (also by their translation decay in the same lemma).

For a continuous input \(f\), define the causal scalar renewal equation
\[
 X(t)=f(t)+\int_0^t g(t-s)X(s)^+\,ds .
 \tag{2}
\]
Equations (4.25)–(4.26) of the SPDE paper give exactly (2) with
\[
 f(t)=Z_0(t)+X_0^+S(t)-\beta\int_0^t S(u)\,du+G^0(t),
\]
where
\[
 G^0(t)=\sqrt a\int_0^t S(t-s)\,dB_s
        -\int_0^t\int_0^\infty \frac{S(y+t-s)}{S(y)}\,\mathcal M(dy,ds).
 \tag{3}
\]
Indeed substitute \(K(t)=\sqrt a\,B_t-\beta t-X(t)^++X_0^+\) into (4.25), add \(X(t)^+\), and integrate the Brownian convolution by parts. Their (3.2), (4.1), (4.5) identify the \(\mathcal M\) control measure as \(g(y)\,dy\,ds\) and the kernel in (3). The noises \(B,\mathcal M\) are independent and the source gives continuous trajectories.

For use on all of \(\mathbb R\), let \(\xi\) be the two-sided version of these independent Gaussian noises on the time slices of the Hilbert space \(\mathcal H=\mathbb R\oplus L^2(g(y)\,dy)\). For \(u\ge0\) write
\[
 A(u)=\left(\sqrt a\,S(u),\ -\frac{S(\,\cdot+u\,)}{S(\,\cdot\,)}\right)\in\mathcal H.
\]
Then \(G^0(t)=\int_0^t A(t-s)\,d\xi_s\), and the centered stationary comparison is \(G(t)=\int_{-\infty}^t A(t-s)\,d\xi_s\). Its covariance at lag \(h\ge0\) is
\[
 k(h)=\int_0^\infty S(y+h)[1+(a-1)S(y)]\,dy>0,\qquad k(0)=v.
 \tag{4}
\]
For the service part, substitute \(y=x+u\) in the inner-product integral \(\int_{u\ge0}\int_{x\ge0}S(x+u)S(x+u+h)g(x)/S(x)^2\,dx\,du\), and use \(\int_0^y g(x)/S(x)^2\,dx=1/S(y)-1\). Add the arrival covariance \(a\int S(y)S(y+h)\,dy\). The same calculation yields the exact truncated-tail norm and bound
\[
 \int_T^\infty\|A(u)\|_{\mathcal H}^2\,du
 =\int_T^\infty \left(a S(y)^2+S(y)^2\big[1/S(y-T)-1\big]\right)dy
 \le(a+1)\int_T^\infty S(y)\,dy=o(T^{-2}).
 \tag{5}
\]
Indeed \(S(y)\le S(y-T)\), and a finite third moment gives \(\int_T^\infty S(y)\,dy\le T^{-2}\int_T^\infty y^2 S(y)\,dy=o(T^{-2})\). Bounded hazard implies \(S(y)>0\) at all finite \(y\) and \(\|A'(u)\|_{\mathcal H}\le C\|A(u)\|_{\mathcal H}\).

The missing past profile \(G_{\rm past}(t)=G(t)-G^0(t)=\int_{-\infty}^0 A(t-s)\,d\xi_s\) on \(t\ge0\) is almost surely in \(H^1(0,\infty)\). In fact its mean-square \(L^2\) norm and that of the integral with \(A'\) are bounded by a constant times \(\int_0^\infty u\|A(u)\|^2du<\infty\), by (5) and Tonelli. The latter integral with \(A'\) is its weak derivative, by testing against compact smooth functions and Gaussian stochastic Fubini. Thus \(G_{\rm past}\) has a bounded continuous version tending to zero. Together with the finite-window continuity of (3), the same split at each integer yields a consistent continuous version of the stationary \(G\) on \(\mathbb R\).

For completeness \(X(t)\) at any fixed \(t>0\) is atomless, even with arbitrary initial data independent of the noise. In (3) regress the continuous Gaussian path \(G^0(s)\), \(0\le s\le t\), against \(G^0(t)\). Its regression function is nonnegative on \([0,t]\) because the vectors \(A(s-u)\) and \(A(t-u)\) have nonnegative inner products there, and this function is 1 at \(t\); \(\operatorname{Var}G^0(t)>0\). The remainder is independent of this Gaussian scalar. The solution map of (2) is monotone in \(f\): the positive part of the wrong-way difference is bounded by its convolution with \(g\), and iteration sends it to zero on a fixed horizon since the \(j\)-fold renewal time tends to infinity. Conditional on the remainder and the initial state, increasing \(G^0(t)\) therefore increases \(X(t)\) by at least the amount of this increase, from the direct input term in (2). Hence there are no atoms, including at zero, under the stationary law.

## 3. The exact left exponent

By (2) the feedback is nonnegative. As \(t\to\infty\) the input \(f(t)\) converges in distribution to the Gaussian of mean \(-\beta\), variance \(v\): the two initial terms vanish and the transient Gaussian variance tends to \(v\) by (5). Consequently \(X_\beta\) stochastically dominates \(G(0)-\beta\). This proves the idle upper bound and also \(p_\beta\ge\mathbb P(G(0)>\beta)\).

For the matching idle lower bound, first note the deterministic finite-window stability bound for (2). If two inputs differ by at most \(\delta\) on a length-\(T\) window starting at 0, the output difference in supremum norm is at most
\[
 \delta\,\mathcal R([0,T]),\qquad \mathcal R=\sum_{j\ge0} g^{*j},\quad g^{*0}=\delta_0 .
 \tag{6}
\]
This follows by iterating the positive convolution inequality for the difference; the remainder is bounded by the finite path supremum times \(\mathbb P(S_j\le T)\to0\), where \(S_j\) is the sum of \(j\) i.i.d. service durations. Also \(\mathcal R([0,T])=O(1+T)\): choose \(b>0\) with \(\mathbb P(\mathrm{service}\ge b)=c>0\). The number of epochs in \([0,T]\) is bounded by the trial number of the \((\lfloor T/b\rfloor+1)\)-st such marked increment, of expectation \((\lfloor T/b\rfloor+1)/c\).

On the infinite past \(s\le0\), the control \(u_\star(s)=-A(-s)/v\) creates the Gaussian regression path \(\phi(s)=-k(-s)/v<0\), with \(\phi(0)=-1\) and energy \(\frac12\int_{-\infty}^0\|u_\star(s)\|^2ds=1/(2v)\). Fix \(\eta>0\), scale the path and control by \(1+\eta\), and truncate the control before \(-T\). The scaled regression path solves (2) on the length-\(T\) window with itself as input, because its positive part vanishes. Uniformly on \([-T,0]\), the truncated control gives a driving path differing from the scaled regression path by at most
\[
 (1+\eta)v^{-1/2}\left(\int_T^\infty\|A(u)\|^2du\right)^{1/2}=o(1/T),
\]
by Cauchy–Schwarz on the omitted controls. Therefore (6) gives terminal error \(o(1)\) as \(T\to\infty\), and the controlled terminal value is less than \(-1-\eta/2\) for a fixed sufficiently large \(T\).

Choose an initial stationary set \(|X_0|+\|Z_0\|_{H^1}\le M\) of positive mass. On that set, the non-Gaussian input terms in (2) divided by the target deviation \(x\) tend to zero uniformly in the fixed window. Apply Cameron–Martin translation to the future white noise and arrival Brownian noise, shifting by \(x\) times the chosen finite-window Hilbert control. An unshifted event where the driving Gaussian supremum and the absolute Gaussian Cameron–Martin score are at most a fixed sufficiently large bound has positive probability. On its translate the driving noise divided by \(x\) approximates the deterministic control input uniformly, and the cost is \(\exp(-x^2\|u\|_{L^2}^2/2-O(x))\). By (6), this forces \(X(T)<-x\) for large \(x\), uniformly in the chosen initial set. The initial mass cost is fixed at this \(\beta\). Stationarity followed by \(\eta\downarrow0\) proves the lower bound in (1).

## 4. The high-staffing exponent by normalized renewal occupation measures

Fix a \(\beta>0\) for the moment. From the stationary-Gaussian construction,
\[
 f(t)=G(t)-\beta+\varepsilon_\beta(t),\quad
 \varepsilon_\beta(t)=Z_0(t)+X_0^+S(t)+\beta\int_t^\infty S(u)\,du-G_{\rm past}(t).
 \tag{7}
\]
For fixed \(\beta\), this error is almost surely bounded and tends to zero; no bound uniform in \(\beta\) is needed.

For each integer \(T>0\), express the renewal solution at time \(T\) as
\[
 X(T)=\sup_c \int_0^T f(T-u)\,\rho_{T,c}(du).
 \tag{8}
\]
Here for a deterministic selector \(c:[0,\infty)\to[0,1]\), take an independent sequence of unit-mean service durations, its partial sums \(S_j\) with \(S_0=0\), and independent uniform coins \(V_j\). Let \(\tau=\inf\{j\ge1:S_j>T\text{ or }V_j>c(S_j)\}\); define the deterministic expected occupation measure
\(\rho_{T,c}(I)=\mathbb E\sum_{j=0}^{\tau-1}\mathbf1_{\{S_j\in I\}}\). Thus it includes the initial atom and its total mass is \(m_{T,c}=\mathbb E\tau\ge1\), finite by (6). To verify (8), expand the integral equation over successive renewal lags: \(X(T-u)^+\ge c(u)X(T-u)\) at every lag, and choosing \(c(u)=\mathbf1_{\{X(T-u)>0\}}\) gives equality. The residual after \(j\) steps is bounded by the solution's finite supremum times \(\mathbb P(S_j\le T)\to0\). The maximizing set in \((0,T)\) is open. Approximate it increasingly by finite unions of bounded intervals with rational endpoints in \((0,T)\); the boundary points have no mass at positive renewal indices, and the initial epoch is always accepted. Dominated convergence for each number of lags, and then the summable bound \(\mathcal R([0,T])\sup_{[0,T]}|f|\) for the series, make (8) a supremum over a countable deterministic class. Add the all-stop selector \(c=0\).

Two occupation estimates hold uniformly over this class. For each integer \(n\ge0\), set \(b_n=\mathbb P(S_\tau\ge n)\). On first reaching \([n,\infty)\) prior to the stopping index, the expected number of visits in the next unit interval, including this first point if it lies there, is at most \(C=\mathcal R([0,1])\) by the fresh renewal property in the step index; killing can only reduce this count. Reaching this interval before \(\tau\) implies \(S_\tau\ge n\). Thus
\[
 \rho_{T,c}([n,n+1))\le C b_n,\qquad
 \sum_{n\ge0}b_n\le1+\mathbb E S_\tau=1+m_{T,c}.
 \tag{9}
\]
Wald's equality here follows directly from summing over \(\{\tau\ge j\}\), measurable before the \(j\)-th duration and coin, using Tonelli on the nonnegative increments and their mean 1. In particular \(b_n\le m_{T,c}/n\) for \(n>0\). Consequently for fixed \(s_0>0\) the normalized mass of \([T-s_0,T]\) is at most \(C' (s_0+2)/(T-s_0-1)\) for \(T>s_0+1\), by covering with unit intervals. Together with (7), this gives, pathwise at this fixed \(\beta\),
\[
 \sup_c \left|\frac{1}{m_{T,c}}\int_0^T\varepsilon_\beta(T-u)\,\rho_{T,c}(du)\right|\longrightarrow0
 \qquad(T\to\infty,\ T\in\mathbb N).
 \tag{10}
\]
Indeed first choose \(s_0\) so the error is small on times at least \(s_0\), then use the vanishing normalized mass and boundedness of the error on earlier times.

Let \(W\) be the supremum, over all integer \(T\) and the countable selectors, of the centered Gaussian variables
\[
 L_{T,c}=\int_0^T G(-u)\,\rho_{T,c}(du)/m_{T,c}.
\]
Their variances are at most \(v\), since the normalized measure is a probability and \(|k(u-v)|\le v\). It equals \(v\) for the all-stop selector. Moreover \(W\) has finite expectation. Write \(A_n=\sup_{s\in[n,n+1]}|G(-s)|\), a stationary sequence with \(\mathbb E A_0^2<\infty\) by Fernique's theorem for the continuous Gaussian path on a compact interval. The nonincreasing weights \(b_n\) in (9) give by summation by parts
\[
 \left|L_{T,c}\right|\le\frac{C}{m_{T,c}}\sum_{n\ge0}b_n A_n
 \le 2C\sup_{N\ge1}\frac1N\sum_{n=0}^{N-1} A_n .
\]
The \(L^2\) maximal ergodic inequality for the backward time shift bounds the right side in \(L^2\); it needs no mixing assumption. Thus Gaussian Borell–TIS applies to the countable family, with upper variance \(v\).

If \(X(T)\ge0\), divide the terms of (8) by their positive masses: the supremum of the normalized terms is nonnegative (for fixed \(T\) the masses lie in \([1,\mathcal R([0,T])]\)). After applying (7) and (10), this implies that the time-\(T\) Gaussian supremum with \(G(T-u)\) in place of \(G(-u)\) is at least \(\beta-o(1)\). For each \(T\) that Gaussian supremum is stochastically bounded by \(W\), by stationarity and inclusion of its selectors in \(W\). Hence for any \(\delta>0\), using stationarity of \(X\) and sending integer \(T\to\infty\) **at fixed \(\beta\)** yields \(p_\beta\le\mathbb P(W\ge\beta-\delta)\). Thus \(p_\beta\le\mathbb P(W\ge\beta)\). The law of \(W\) depends on service and arrival laws but not \(\beta\). Borell–TIS and the Gaussian lower bound from §3 now give the exact large-staffing exponent in (1).

## 5. Fixed-\(n\) observation convention and prior

At each fixed \(\beta\), non-atomicity gives both inner queue-size probability limits from Aghajani–Ramanan Theorem 2.2, so (1) applies to Goldberg's \(p_B\) and \(F_{\rm idle,B}\) in their stated nested order. If delay is sampled just before a stationary arrival rather than at an arbitrary stationary time, the diffusion-scale law is the same in this setting. Indeed use renewal Palm inversion across the next gap \(L=U/\lambda_n\). That fresh gap is independent of the state before the tagged arrival, and until the next arrival the count changes from that prearrival value by at most one plus the service completions in the interval. With bounded service hazard the expected conditional completion count is at most \(n\|g/S\|_\infty L\). Thus for bounded Lipschitz tests of the scaled occupancy, the difference between the Palm and time-stationary expectations is at most a constant times \(\lambda_n\mathbb E[L(1+nL)]/\sqrt n=O(n^{-1/2})\). This uses no Poisson sampling assumption. With simultaneous arrivals, use indexed arrival order and the zero-length Palm gaps contribute no time integral.

Goldberg's Theorems 1 and 3 gave nonmatching log bounds in a different broad assumption class and his §8.3 already gives the Poisson Gaussian comparison bound through the infinite-server queue. The Gaussian covariance in (4) is the usual infinite-server covariance, not a new formula for that queue. What is new here is its exact use for both original coefficients under the general-service SPDE hypotheses: the all-negative Cameron–Martin path attains the comparison exponent, and the normalized stopped-renewal occupations control the opposite large-staffing probability. Literature checks through the current primary sources did not locate the stated exact equality or the general-service coefficient. No claim is made about the unsolved assumptions outside the cited stationary-interchange setting.
