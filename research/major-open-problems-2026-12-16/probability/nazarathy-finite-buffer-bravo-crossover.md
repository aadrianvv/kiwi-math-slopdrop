# The \(1/K\) load-window crossover for finite-buffer BRAVO

**Theorem.** Use the finite-buffer GI/G/1 model and serial tie convention of the critical BRAVO proof, with capacity \(K\) including service. Normalize service durations to a fixed nonnegative law \(V\) with mean \(1\); offered gaps have law \(U/\lambda\), where \(U\) has mean \(1\), independently of the service stream. Both fixed laws have all positive integer moments. Write \(a_2=\operatorname{Var}U,\ s_2=\operatorname{Var}V,\ \sigma^2=a_2+s_2\), and assume \(\sigma^2>0\). For \(n=K-1\) take \(\lambda=1+\beta/n\). For each fixed compact real \(\beta\)-range there are, uniformly on that range as \(K\to\infty\),
\[
 \lambda_K:=\lim_{t\to\infty}\frac{\mathbb E D(t)}t
    =1-\frac{\kappa_\beta}{n}+O(n^{-2}),\qquad
 \frac{v_K}{\lambda_K}=\mathcal V(\beta)+O(n^{-1}),
 \quad v_K:=\lim_{t\to\infty}\frac{\operatorname{Var}D(t)}t ,
\]
where \(\theta=2\beta/\sigma^2,\ \kappa_\beta=\beta/(e^\theta-1)\), and
\[
 \boxed{\displaystyle
 \mathcal V(\beta)=(a_2+e^\theta s_2)
       \frac{e^{2\theta}-1-2\theta e^\theta}{(e^\theta-1)^3}.}       \tag{1}
\]
At zero the values are \(\kappa_0=\sigma^2/2,\ \mathcal V(0)=\sigma^2/3\). The long-time limits are taken first, as in Nazarathy's conjecture, and hold in stationarity and from the empty start. The two ends of the *limiting curve* are \(a_2\) at \(-\infty\) and \(s_2\) at \(+\infty\); no error uniformly over unbounded \(\beta\), and no assertion about taking diffusion time before infinite time, is made. When \(\sigma^2=0\) the deterministic arrival and service schedules instead give zero variance rate and mean \(\min(\lambda,1)\) for \(K\ge2\): after the first arrival, gaps at least the service time give disjoint deterministic services, while shorter gaps keep a second slot supplied before each departure. A phase or initial finite residual only adds a bounded count error.

Proof is a drift extension of `nazarathy-finite-buffer-bravo-conjecture.md`; we use its serial reset/strip comparisons, writing all changed estimates and the required uniform second moments below.

## 1. Uniform partial cycles and a drift corrector

As in the critical proof, cut i.i.d. cycles just before the arrivals following strictly positive idle time. Write \(T,I,L,A,C\) for cycle duration, idle time, loss count, offered arrivals and starts; in a full cycle the departure count equals \(C\). The same stop is used from a partial state with remaining arrival/service times \(a,s\) and with \(X=x\). In fixed \(K\) all moments still exist by the short-service/long-gap argument in critical §1: find \(u_0>v_0\) of positive tail probabilities for the two unit-rate laws, then lower \(u_0\) slightly and use \(\lambda\to1\) uniformly on the fixed \(\beta\)-range. The count and duration estimates there work with fresh gaps \(U/\lambda\), with constants at this stage allowed to depend on \(K\). We always take \(n\) large enough that \(1/2\le\lambda\le2\).

Let \(R_a,R_s\) be the residual clocks, \(W\) the number waiting, and
\[
 X=W-\lambda R_a+R_s,\qquad
 dX=dM_a-dM_s+(\beta/n)\,dt+dI-dL .                               \tag{2}
\]
The centered reset marks of \(M_a,M_s\) are \(1-U,1-V\), respectively. Indeed \(dA=\lambda\,dt+dM_a+\lambda\,dR_a\) and \(dC=dt-dI+dM_s+dR_s\). At a reset let \(\xi\) be the pure jump of \(M_a-M_s\); the actual jump is \(\xi-\mathbf1_{\rm loss}\). At losses \(X_-=n+R_s\). During the final idle interval \(X=-\lambda R_a\); ordinary time has \(0\le W\le n\). The stop has \(X=R_a=R_s=0\). Put \(B=\mathbb ET/n\), \(i=\mathbb EI,\ \ell=\mathbb EL\) and
\[
 H=1+a+s+|x|+i+\ell+|\beta|B,\qquad
 \ell=x+i+\beta B,\qquad H\le C(1+a+s+|x|+i+B).
\]

The uniform consequences of the critical strip proof are, for all fixed \(p\ge1\),
\[
 \begin{split}
 A_j+S_j&\le C(j+1)H,\\
 \mathbb EI^p&\le a^p+C_pH,\qquad i\le R+a+\varepsilon H,\\
 \mathbb EH_p&\le C_p((1+s)^{p+1}+H),
   \qquad H_p=\sum_{\rm losses}(1+R_s)^p .                         \tag{3}
 \end{split}
\]
Here \(A_j,S_j\) are the expected reset counts in either \(j\)-layer of the actual occupancy, and \(R\) in the second line can be chosen for any \(\varepsilon>0\). To verify the transfer: the convex strip test with \(0\le f'\le1\) costs at most \(|\beta|B\) extra from continuous drift, so its bound is \(C(b+1)H\) in a strip of length \(b\). The pure-jump law has exactly its critical variance and truncation. For transfer to occupancy, the fresh count bounds in critical §2 can uniformly be taken as \(2+N_U(2v)\) within a service of length \(v\), and \(2+N_V(2U)\) in a fresh gap \(U/\lambda\). Their fixed moments follow from the renewal bound there. Thus the long-service term in the layer comparison still has coefficient tending to zero as its truncation threshold grows, and the idle tail term is now bounded using \(\mathbb E[2U(3+N_V(2U));2U>R]\) times \(CH\). The zero-arrival-variance case still has \(\lambda R_a\le1\) after the initial gap, so the service-clock strip and the separate empty-arrival charge cover it. The lost-arrival estimate uses only the same upper layer and the service duration. Starting inside an already-certified positive idle interval gives \(T=I=a\) directly. All these comparisons apply at serial intermediate resets without treating their simultaneous neighbors as earlier revealed marks.

For later use, write
\[
 Z_p=\int_0^T(1+R_a+R_s)^p\,dt+
       \sum_{\rm resets}(1+R_a^-+R_s^-+|\xi|)^p.
\]
With all constants uniform in the stated \(\beta\)-range,
\[
 \mathbb E Z_p\le C_p\big(\mathbb ET+(1+a+s)^{p+1}\big).           \tag{4}
\]
For the integral, each complete clock contributes at most its sampled duration to the power \(p+1\), and the initial residuals contribute \(O((1+a+s)^{p+1})\). At an arrival the other-clock residual is charged to its containing service, bounded by \(V^p(2+N_U(2V))\); at a start use the corresponding arriving gap. The initial partial service/gap give \(O((1+s)^{p+1}+(1+a)^{p+1})\); the fresh marks use their fixed \(p\)-moment. Recall \(\mathbb EA=\lambda(\mathbb ET-a)\) and \(\mathbb EC=\mathbb ET-i-s\), by the endpoint identities. This proves (4) also if one initial clock is due at time zero.

For a bounded Lipschitz \(g\) let \(S_a(g),S_s(g)\) be its sums at the two reset clocks, evaluated at \(X_-/n\). There are exact representations
\[
 S_a(g)=\lambda\int g\,dt+M_{a,g}+J_a,\qquad
 S_s(g)=\int g\,dt+M_{s,g}+J_s,                                  \tag{5}
\]
where the \(M\)'s are predictable weighted reset martingales, and the time integrands are \(g(X/n)\). Stieltjes integration by parts with the residual equations gives
\[
 |J_a|+|J_s|\le C_g\big(a+s+I+n^{-1}Z_2\big).                     \tag{6}
\]
The boundary residuals give \(O(a+s)\), the \(dI\) term gives \(O(I)\), and \(\int R_+\,d(g(X/n))\) uses the **post**-reset residual against the change in \(g\). It is bounded by \(C_g/n\) times the jump weights in \(Z_2\), since the new residual is \(O(1+|\xi|)\). The continuous \(X\)-speed is at most \(2+|\beta|/n\), so the same bound includes the continuous integral. These are pathwise bounds. For partial-state *first* moments one needs the sharper bound
\[
 \mathbb E(|J_a|+|J_s|)\le
        C_g\big(a+s+i+n^{-1}(\mathbb ET+(1+a+s)^2)\big).           \tag{6a}
\]
At an arrival the fresh \(U\) determines both its own post-reset residual \(U/\lambda\) and the bound \(1+|1-U|\) for its jump. The other residual was known before the new \(U\). Therefore the conditional expectation of the post-residual times the jump bound is at most \(C(1+R_s^-)\), by the fixed second moment of \(U\). At a start the same calculation uses \(V\) and \(R_a^-\). The continuous variation is bounded by \(C_g/n\) times the integral of the sum of residuals. Thus the expectation of the variation is controlled by \(C_g\mathbb EZ_1/n\), not by the higher initial residual powers in the crude \(Z_2\). Predictable conditional means are zero and the two weighted martingale variances are \(O_g(\mathbb ET)\).

On \([0,1]\) define
\[
 w(y)=\frac{e^{\theta(1-y)}-1}{e^\theta-1},\qquad
 \beta w+\tfrac12\sigma^2 w'=-\kappa_\beta,\quad w(0)=1,\ w(1)=0 .
\]
At zero \(w=1-y\). Extend \(w\) to \(\mathbb R\) smoothly by multiplying the same analytic formula by a fixed cutoff supported on \([-1,2]\) and identically one in a neighborhood of \([0,1]\). The \(C^2\) bounds are uniform in compact \(\beta\). Set \(F(x)=n\int_0^{x/n}w(y)\,dy\), so \(|F(x)|\le C|x|\).

Apply \(F\) to (2), expanding hypothetical pure jumps to second order. The first order term is the martingale \(M_F=\sum_{\rm resets}w(X_-/n)\xi\). The quadratic term is \((2n)^{-1}\sum w'(X_-/n)\xi^2\), and the remainder is bounded by \(C Z_3/n^2\). At a loss, the correction to the hypothetical pure jump is \(F(X_-+\xi-1)-F(X_-+\xi)\), bounded by \(C(1+R_s+|\xi|)/n\) because \(w(1)=0\). The \(dI\) term is \(I+O(I^2/n)\), since \(w(0)=1\) and the observed final idle interval has \(|X|=\lambda R_a\) with \(\int_{\rm idle}R_a\,dt=I^2/2\). In the pure quadratic term replace \(\xi^2\) by its conditional moment \(a_2\) or \(s_2\), adding a centered martingale, and use (5). The discrepancy \(\lambda-1\) in the arrival quadratic term costs \(C T/n^2\). Finally \(\beta w+\frac12\sigma^2w'+\kappa_\beta\) is bounded Lipschitz and vanishes on \([0,1]\); its time integral times \(1/n\) is \(O(Z_1/n^2)\) because ordinary-time \(\operatorname{dist}(X,[0,n])\le2(R_a+R_s)\). The conditional expectations therefore give
\[
 |i+F(x)-\kappa_\beta B|
  \le\frac Cn\big(B+H+(1+a+s)^2\big).                             \tag{7}
\]
For this first-moment partial-state step, use the actual Taylor bound \(C n^{-2}\sum_{\rm resets}|\xi|^3\), whose expectation is \(O(\mathbb ET/n^2)\) by predictable eligibility of every fresh mark, rather than applying (4) to the larger whole \(Z_3\). Use (6a) for the weighted event error and (4) with \(p=1\) for the off-strip error. The remaining expectation is bounded by \(C(a+s+i+\mathbb EI^2+\mathbb EH_1+\ell)/n\), using predictability of loss before its new gap. This gives (7) by (3). The crude pathwise \(Z_2,Z_3\) bounds will only be used for full-cycle second moments, where \(a=s=0\).

The positive continuous \(\kappa_\beta\) is bounded away from zero on the compact range. First (3) and the bound on \(H\) give \(i\le C_\eta(1+a+s+|x|)+\eta B\) with arbitrary fixed small \(\eta\) by choosing its truncation large. Then (7), with \(\eta<\inf\kappa_\beta/4\) and \(n\) large, absorbs the \(B\)-terms. It follows that
\[
 B+H\le C\big(1+a+s+|x|+(1+a+s)^2/n\big).                         \tag{8}
\]
In particular \(\mathbb ET\le Cn^2(1+a+s)^2\) from arbitrary partial states, since \(|x|\le n+1+2a+s\) at serial states. For a full cycle \(B,H=O(1)\), so \(i=\kappa_\beta B+O(1/n)\). Also \(i\ge \mathbb E(U/\lambda-V)_+\) by the first service on the no-intervening-arrival event; that lower bound is uniformly positive by the choice of \(u_0,v_0\). Consequently \(\mathbb ET\asymp n\).

## 2. Complete cycle second moments and the fitted occupation

The following moment bounds in full cycles are uniform:
\[
 \mathbb E I^p+\mathbb E H_p=O_p(1),\quad
 \mathbb E H_1^2=O(n),\quad \mathbb E Z_p^2=O_p(n^3).               \tag{9}
\]
The first is (3), (8). For \(H_1^2\), condition at each loss after revealing its fresh gap; the expected future \(H_1\) is at most \(C[n+(1+U+R_s)^2]\) by (3), (8). The current weight is independent of that fresh \(U\) at the loss, so summing the ordered cross terms uses just \(n\,\mathbb EH_1+\mathbb EH_3=O(n)\); the diagonal uses \(\mathbb EH_2\). For \(Z_p^2\), view \(Z_p\) as an additive measure over continuous time and the serially ordered reset atoms. Conditional on a current state, the expected remaining \(Z_p\) is bounded by \(C_p n^2(1+a+s)^{p+1}\) from (4), (8). At a reset the post-state \(1+a+s\) is at most \(C(1+R_a^-+R_s^-+|\xi|)\), so chronological cross terms, including those at identical clock times but different serial indices, are bounded by \(C_p n^2 \mathbb EZ_{2p+1}=O_p(n^3)\) after conditioning at that atom or (for the continuous term) at the current time and integrating. The sum of squares of atom weights is bounded by \(\mathbb EZ_{2p}=O_p(n)\). If a positive idle period already certifies stopping at the next arrival, the same partial bounds hold with the deterministic remaining gap. In particular \(\mathbb ET^2=O(n^3)\).

The stationary density of the corresponding reflected diffusion is used here only as an explicit integrating factor. Let \(\pi_\theta(dy)=\theta e^{\theta y}dy/(e^\theta-1)\) on \([0,1]\), uniform at \(\theta=0\). For every bounded Lipschitz \(g\) we claim
\[
 \mathbb E S_a(g)=\mathbb ET\,\pi_\theta(g)+O_g(1),\qquad
 \mathbb E S_s(g)=\mathbb ET\,\pi_\theta(g)+O_g(1).                 \tag{10}
\]
Solve \(\beta\psi'+\sigma^2\psi''/2=g-\pi_\theta(g)\) on \([0,1]\), with \(\psi'(0)=\psi'(1)=0\), by
\[
 \psi'(y)=(2/\sigma^2)e^{-\theta y}\int_0^y e^{\theta u}
                            (g(u)-\pi_\theta(g))\,du .
\]
Extend this derivative by the same cutoff; \(\psi'\) is bounded, and \(\psi''\) is bounded Lipschitz uniformly in the window. Apply \(n^2\psi(X/n)\) over a full cycle, with zero endpoint difference. At a loss the correction is bounded by \(C_g(1+R_s+|\xi|)\), since \(\psi'(1)=0\); idle costs \(O_g(I^2)\) since \(\psi'(0)=0\). The cubic remainder is \(O_g(Z_3/n)\). Replacing the quadratic event sums by time via (5)–(6), including replacing their arrival prefactor \(\lambda\) by 1, costs \(O_g(1)\) in expectation. The off-strip error in the equation for \(\psi\) costs \(O_g(Z_1/n)\). By (3), (4), (8), (9) these are all \(O_g(1)\) in expectation; the main term is \(\mathbb E\int (g-\pi_\theta(g))\,dt\). Applying (5) again gives (10).

## 3. Infinite-time variance and calculation

In a complete cycle the same pathwise expansion used in (7) reads
\[
 I=-M_F+\frac{\kappa_\beta}{n}T+E,\qquad
       |\mathbb EE|=O(n^{-1}),\quad \mathbb E E^2=O(n^{-1}).        \tag{11}
\]
For the second estimate, the centered squared-jump term and the two martingales of (5), each multiplied by \(1/n\), contribute \(O(\mathbb ET/n^2)=O(n^{-1})\) to the second moment. All the bulk errors in that expansion are bounded by \(C Z_3/n^2\): cubic Taylor, replacing \(\lambda\) by 1, off-strip, and the residual variation part of (6) divided by \(n\). Their squared mean is \(O(n^{-1})\) by (9). The boundary errors are bounded by \(C/n\) times \(I+I^2+H_1+\sum_{\rm losses}|\xi|\). The loss-only sum after subtracting \(\mathbb E|1-U|\,L\) is a martingale of variance \(O(\mathbb EL)=O(1)\) because loss is decided before the new gap, and \(L\le H_1\). Equation (9) finishes the \(L^2\) bound. The mean estimate follows directly from (7) with (8), or from the first moment bounds for the same errors.

Now \(C=T-I+M_s\) gives \(\lambda_K=1-\kappa_\beta/n-\mathbb EE/\mathbb ET\). For centered cycle counts,
\[
 C-\lambda_K T=M_s+M_F-\Big(E-\frac{\mathbb EE}{\mathbb ET}T\Big).
\]
The last parenthesis has second moment \(O(n^{-1})\) by (9), (11). The first part has second moment \(O(n)\), and its variance divided by \(\mathbb ET\), by the predictable isometry and (10), is
\[
 a_2\int w^2\,d\pi_\theta+s_2\int(1-w)^2\,d\pi_\theta+O(n^{-1}).
\]
The two reset coefficients are \(w\) and \(1-w\), respectively, since service contributes \(\xi=V-1\) in \(M_F\) and \(1-V\) in \(M_s\). Cauchy–Schwarz bounds the cross-error cost in the cycle second moment by \(O(1)\). At each fixed \(K\) this cycle second moment divided by \(\mathbb ET\) is the actual departure variance rate: the full-cycle crossing martingale and bounded-\(L^2\) crossing remainder argument in critical §4 applies with the fixed-\(K\) all-moment bounds already verified, including delayed and stationary start. Its remainder need not be uniform in \(K\); time is taken to infinity first. Division by \(\lambda_K=1+O(n^{-1})\) does not affect the error.

When \(\theta\ne0\), change variables \(t=e^{\theta y}\); the expectation under \(\pi_\theta\) is \((e^\theta-1)^{-1}\int_1^{e^\theta}\), with the orientation also valid for negative \(\theta\). Integrating \((e^\theta/t-1)^2/(e^\theta-1)^2\) and \(e^{2\theta}(1-1/t)^2/(e^\theta-1)^2\) gives (1). At zero the two integrals are each \(1/3\). At the two infinities the weights tend to \((1,0)\) and \((0,1)\), directly by (1). A qualitative distinction from equal clock variances is \(\mathcal V'(0)=(s_2-a_2)/(3\sigma^2)\), where the derivative is with respect to \(\beta\): for unequal variability zero is not a local minimizer of the limiting crossover. This derivative follows from the \(\theta\)-expansions \(\int w^2d\pi_\theta=1/3-\theta/6+O(\theta^2)\) and \(\int(1-w)^2d\pi_\theta=1/3+\theta/6+O(\theta^2)\).

**Exact prior and scope.** [Nazarathy–Weiss 2008, Corollary 4.1/Eq. (21), §5](https://people.smp.uq.edu.au/YoniNazarathy/pub/0336.pdf#page=12) already gives the finite M/M/1/K formula (and numerically explores asymmetric phase-type examples). Inserting \(\rho=1+\beta/n\) in their formula gives (1) with \(a_2=s_2=1\) immediately. This is not a new Markov result. [Berger–Whitt 1992, Theorems 4.1, 4.3–4.5](https://people.csail.mit.edu/awberger/papers/BergerWhitt_BrownianApproxForRateControlThrottleAndGG1CQueue_1992.pdf#page=15) and [Williams 1992](https://doi.org/10.2307/3214730) give the related drifted Brownian *boundary-local-time* variance constants; Berger–Whitt explicitly distinguish finite-horizon heavy-traffic convergence from the long-time-first validity of their approximations (discussion around (47) and (53)–(57)). [Whitt–You 2018](https://doi.org/10.1287/stsy.2018.0011) gives a stationary *infinite-buffer* heavy-traffic departure-process/variance-function limit. [Daley–van Leeuwaarden–Nazarathy 2015, §5](https://arxiv.org/pdf/1308.0933#page=16) resolves a different, Markovian many-server drift crossover in the QED scaling. [Daley–Nazarathy–Wang 2026, §1](https://doi.org/10.1007/s11134-026-09974-5) still describes even the general zero-drift finite-buffer coefficient as conjectured. The extension here is the actual long-time-first **general renewal**, single-server finite-queue departure-count crossover with a uniform compact-window error, not a diffusion computation, many-server claim, or minimal moment theorem.
