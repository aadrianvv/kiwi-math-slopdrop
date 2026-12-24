# The exact discounted busy-period tail: the Kulik–Palmowski conjecture is false

**Status.** Candidate proof, frozen 18 December 2026 for independent hostile review. This concerns the **heavy-tailed Conjecture 4.2** in R. Kulik and Z. Palmowski, *Tail behaviour of the area under a random process, with applications to queueing systems, insurance and percolations*, Queueing Systems 68 (2011), 275–284, [published paper](https://doi.org/10.1007/s11134-011-9242-1), [literal displayed conjecture in §4.2, PDF p.6](https://arxiv.org/pdf/1102.1095#page=6). It asks whether for fixed \(\theta>0\), a power \(f(w)=w^k\), and subexponential service in a stable \(GI/GI/1\), the tail of \(\int_0^\tau e^{-\theta t}W(t)^k\,dt\) is equivalent to \(\Pr(\tau>(\theta x)^{1/k}/(1-\rho))\). It is not the identically numbered light-tailed Open Problem 4.2. The paper's origin convention is ambiguous: [§2, lines 52–55](https://arxiv.org/pdf/1102.1095#page=2) calls the queue stationary and defines its first empty time, which at a stationary observation is the **forward residual** busy time (zero if idle). Its equation (5), cited theorem, and drawing from the beginning of a busy period instead use the **generic** busy period started by one arrival. We disprove both readings, already with Poisson arrivals and \(k=1\): Pareto service for a generic busy start, and Weibull service for a stationary observation (§4). We give an exact replacement for the generic busy period for general renewal input and a broad subexponential class, not a replacement theorem for every subexponential law.

**Nearest prior.** De Meyer–Teugels [J. Appl. Probab. 17 (1980)](https://www.cambridge.org/core/journals/journal-of-applied-probability/article/abs/on-the-asymptotic-behaviour-of-the-distributions-of-the-busy-period-and-service-time-in-mg1/65886F1CE41502661B74C572ADC72EC1) give the ordinary \(M/G/1\) busy-period tail for regularly varying service (also equation (5) of the question paper in this case). Denisov–Perfilev–Wachtel [arXiv:1907.01280](https://arxiv.org/abs/1907.01280) analyze the **undiscounted** area and cite that different question, Conjecture 2.2. [Tang (2005)](https://www.cambridge.org/core/journals/journal-of-applied-probability/article/heavy-tails-of-discounted-aggregate-claims-in-the-continuoustime-renewal-model/365B8BEBFCAA935CD1E097447356D549), Hao–Tang (2008), [Chen et al. (2010), Thm. 2.1](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/E173B3C8B1DC569C6366780DD300BA7F/S0001867800004559a.pdf/subexponential-tails-of-discounted-aggregate-claims-in-a-time-dependent-renewal-risk-model.pdf#page=6), and [Chen (2020), Thms. 1.2, 3.1](https://stat.uiowa.edu/sites/stat.uiowa.edu/files/2024-04/2019-c-SPL.pdf) give antecedents for the **exogenous** weighted renewal-risk sums. They do not allow simply conditioning on which services belong to this busy period, since that changes the law of earlier marks. Targeted searches for the literal conjecture and for busy-period discounted workload did not find an exact prior. The proof below is independent of the weighted-sum imports.

## 1. Statement and comparison with the original conjecture

Let \(T_0=0,\ T_i=\sum_{j=1}^i A_j\) for i.i.d. strictly positive finite-mean interarrival times. Let \(B_i>0\) be i.i.d. service times of finite mean, independent of all arrival times, and assume \(0<\rho=\mathbb E B_0/\mathbb E A_1<1\). The work-conserving server has rate one. Start empty with customer 0 at zero and stop at the end \(\tau\) of that busy period; on a completion/arrival tie, take the busy period to have ended before the new arrival. This convention makes no difference in the Poisson refutation below. Set \(W(t)=0\) after \(\tau\). The negative drift of total input minus time shows \(\tau<\infty\) almost surely. Set
\[
J_i=\mathbf1_{\{T_i<\tau\}},\qquad
I_{k,\theta}=\int_0^\tau e^{-\theta t} W(t)^k\,dt,\qquad
b=(\theta x)^{1/k},\qquad m=\min(k,1).
\]
Here \(k,\theta>0\) are fixed. \(J_i\) is measurable using only arrival epochs through \(T_i\) and service marks before \(i\), in particular before seeing \(B_i\).

Write \(\overline G(y)=\Pr(B_0^m>y)\), and assume \(G\) is subexponential and its tail has positive decrease in the following explicit sense:
\[
\exists\,a,L,y_0>0:\quad \overline G(z y)\le Lz^{-a}\overline G(y)
\quad(z\ge1,\ y\ge y_0).                                                     \tag{1}
\]
Then
\[
\boxed{\displaystyle
\Pr(I_{k,\theta}>x)\ \sim\
\mathbb E\sum_{i\ge0}J_i\,\overline F_B(b e^{\theta T_i/k}).}                  \tag{2}
\]
The right-hand side is between \(\overline F_B(b)\) and a constant multiple of it. At the same relative accuracy the event in (2) is the event that some **busy-period** service \(B_i>b e^{\theta T_i/k}\); the probability of two such services is \(o(\overline F_B(b))\).

If \(\overline F_B\) varies regularly with index \(-\alpha\), \(\alpha>1\), the hypotheses hold for every \(k>0\) and (2) becomes
\[
\Pr(I_{k,\theta}>x)\sim
\overline F_B(b)\ \mathbb E\sum_{i\ge0}J_i e^{-sT_i},
\qquad s=\theta\alpha/k.                                                      \tag{3}
\]
For fixed \(k\ge1\), (2) also covers rapidly varying subexponential tails such as lognormal and stretched exponential \(e^{-y^\beta}\), \(0<\beta<1\). Indeed rapid variation gives (1) by iterating the bound at any one scaling factor \(z_0>1\), and the subexponential condition is the usual one. In this rapidly varying case (2) reduces to just \(\overline F_B(b)\), since every \(T_i>0\) for \(i>0\) and (1) provides summable domination.

For Poisson arrivals of rate \(\lambda>0\), (3)'s coefficient is
\[
C_s=1+\lambda\,\mathbb E\int_0^\tau e^{-s t}\,dt
=1+\frac{\lambda}{s}(1-\mathbb E e^{-s\tau})
<1+\lambda\mathbb E\tau=\frac1{1-\rho}.                                     \tag{4}
\]
The compensator applies because the busy indicator just before an arrival is predictable; ties have probability zero. To verify the last mean, let \(Z(t)\) be the total service marks at arrivals in \((0,t]\). Optional stopping of \(Z(t)-\rho t\) at the bounded \(\tau\wedge t\), and nonnegativity of \(B_0+Z(\tau\wedge t)-(\tau\wedge t)\), give \(\mathbb E(\tau\wedge t)\le\mathbb E B_0/(1-\rho)\). Now \(\tau<\infty\), \(B_0+Z(\tau)-\tau=0\) and monotone convergence in both stopped positive quantities give equality. The strict inequality holds because \(\tau>0\) almost surely and \(s>0\). In contrast the proposed right-hand side, by De Meyer–Teugels, has coefficient \(1/(1-\rho)\) times \(\overline F_B(b)\). Thus the ratio of the two conjectured equivalents tends to \((1-\rho)C_s<1\). The missing factor discounts the **time of the large service**, not the duration of the busy period.

## 2. A predictable discounted-sum lemma

Put \(Y_i=B_i^m,\ r=\theta m/k,\ w_i=e^{-rT_i}\), and consider any indicators \(J_i\) measurable in the arrival epochs through \(T_i\) and in \(Y_j,\ j<i\), with \(J_0=1\). This more general setting is used only for the sum statement; the workload uses its own busy indicators. For
\[
S=\sum_i J_i w_iY_i,\qquad M=\sup_{i:J_i=1} w_iY_i,\qquad
L(y)=\mathbb E\sum_i J_i\overline G(y/w_i)
\]
we prove \(\Pr(M>y)\sim\Pr(S>y)\sim L(y)\), and \(\Pr(S>y,M\le y)=o(\overline G(y))\).

**Counting and an absolute late bound.** The number of renewal epochs after an initial first epoch in an interval of length one is stochastically bounded by a fresh renewal count \(N(1)\). If \(U_1,\ldots,U_n\) are gaps, \(\Pr(N(t)\ge n)\le e^{u t}(\mathbb E e^{-u A_1})^n\) for \(u>0\). Strict positivity of \(A_1\) allows arbitrarily small geometric bases, so \(N(t)\) has every exponential moment at fixed \(t\). This bound also holds for the *next* first epoch after any deterministic observation time (including the epoch at that time): its residual may be arbitrary conditional on the past, but after that epoch the next gaps are fresh. This follows directly by conditioning on its first index, which is detected without reading the later gaps. Service marks at and after the first epoch remain independent of the count and the past read strictly before that epoch. In particular, for every integer \(H\) and every slab \([H+j,H+j+1)\), the unweighted total \(Z_{H+j}\) of all \(Y_i\) in the slab satisfies
\[
\Pr(Z_{H+j}>z\mid\mathcal H_H)\le K\overline G(z)\quad(z\ge0),                 \tag{5}
\]
where \(\mathcal H_H\) includes the arrivals and marks strictly before \(H\) and may reveal whether an arrival occurs at \(H\), but not its mark. To see this, apply the count bound at \(H+j\) and use the tower property, conditioning on arrival epochs for the independent fresh marks. In particular the early retained sum is \(\mathcal H_H\)-measurable.

For clarity, the Kesten estimate used in (5) is immediate in this nonnegative setting. Writing \(a_n=\sup_{z\ge0}\overline{G^{*n}}(z)/\overline G(z)\), convolution at \(z\) is bounded by \(\overline G(z)+a_n(\overline{G^{*2}}(z)-\overline G(z))\). At large \(z\) this gives the recursion \(a_{n+1}\le1+(1+\epsilon)a_n\); at the bounded small values use \(1/\overline G(z_0)\). Thus \(a_n\le K_\epsilon(1+\epsilon)^n\). Apply this with \(1+N(1)\) as the dominating random count. Likewise the sum over any fixed initial interval \([0,H)\), including the customer at zero, has a tail bounded by \(K_H\overline G\). All weighted sums are almost surely finite by the uniform mean slab count and \(\mathbb E Y_0<\infty\).

Let \(R_H=\sum_{T_i\ge H}J_i w_iY_i\). It is bounded by \(\sum_{j\ge0}e^{-r(H+j)}Z_{H+j}\). Allocate fractions \(\beta_j=(1-e^{-r/2})e^{-rj/2}\), whose sum is one. If the sum exceeds \(y\), some \(Z_{H+j}>y\beta_j e^{r(H+j)}\). For \(H\) sufficiently large all thresholds are at least \(y\); using (5) and (1) gives, uniformly in the early history,
\[
\Pr(R_H>y\mid\mathcal H_H)\le C e^{-arH}\overline G(y)\quad(y\ge y_0).        \tag{6}
\]
The omitted portion of \(L(y)\) from \(T_i\ge H\) is likewise at most \(C'e^{-arH}\overline G(y)\) by (1) and the uniform mean slab count. In particular \(L(y)=O(\overline G(y))\).

**The actual early sum.** On \([0,H)\) call the retained sum \(S_H\), retained maximum \(M_H\), and the restricted tail sum \(L_H\). Conditional on the arrival schedule in the interval there are finitely many marks \(n\), still independent. Predictability in mark index gives
\(\sum_{T_i<H}\Pr(J_i=1,w_iY_i>y)\), with expectation \(L_H(y)\); pair intersections are bounded by \(\mathbb E[n^2]\overline G(y)^2\) by dropping both indicators. Hence \(\Pr(M_H>y)=L_H(y)+o(\overline G(y))\).

We verify \(\Pr(S_H>y,M_H\le y)=o(\overline G(y))\) without conditioning on the set of retained marks. First suppose **all** early weighted marks are at most \(y\). For fixed \(n\), if two raw marks exceed \(h=h(y)\to\infty\) and the retained sum exceeds \(y\), the unweighted sum of all \(n\) exceeds \(y\). That event has probability \(o(\overline G(y))\): subtract from its tail the disjoint events that one mark exceeds \(y\) and all others are at most \(h\), and use \(\overline{G^{*n}}(y)\sim n\overline G(y)\). Otherwise at most one raw mark exceeds \(h\), and to exceed \(y\) some \(w_iY_i\) must be in \((y-(n-1)h,y]\). These bands have total probability \(o(\overline G(y))\) by long-tailedness and \(e^{-rH}\le w_i\le1\). In detail choose increasing \(h_0(u)\to\infty,\ h_0(u)=o(u)\), with uniform tail insensitivity on shifts of size at most \(h_0(u)\), and take \(h(y)\le e^{-rH}h_0(y)/n\). The bounds are uniform in the fixed-\(n\) schedule. Dominate the ratio by the Kesten bound and average over \(n\), using its exponential moment.

In the other case an early **unretained** mark \(i\) has \(w_iY_i>y\). If \(S_H>y\), the unweighted sum of all early marks except \(i\) exceeds \(y\). Drop the activity condition and condition only on the schedule. Independence of \(Y_i\) and the other marks bounds the event by \(n\overline G(y)K_\epsilon(1+\epsilon)^{n}\overline G(y)\), hence \(O(\overline G(y)^2)\) on averaging. We obtain \(\Pr(S_H>y)=L_H(y)+o(\overline G(y))\).

**Why an additive cutoff suffices.** For fixed \(H\) take a diverging, \(o(y)\) shift \(h\) so that \(L_H(y-h)=L_H(y)+o(\overline G(y))\) and \(\overline G(y-h)\sim\overline G(y)\), using the same long-tail insensitivity on the fixed compact range of weights. For the event \(S_H+R_H>y\), either one part exceeds \(y-h\), or both exceed \(h\). The latter event with sum greater than \(y\) has probability \(o(\overline G(y))\): by (6), conditioning on the early history upper bounds it by
\[
C e^{-arH}\,\mathbb E\!\left[\mathbf1_{\{S_H>h\}}
                 \overline G(\max(h,y-S_H))\right].
\]
The function of \(S_H\) is nonnegative and increasing, so its expectation is bounded by \(K_H\) times the corresponding expectation for \(Y_1'\sim G\) by tail domination (layer cake). The latter is \(\Pr(Y_1'+Y_2'>y,Y_1',Y_2'>h)=o(\overline G(y))\), by subtracting the two disjoint events with one above \(y\) and the other at most \(h\) from the subexponential convolution. Thus for each fixed \(H\),
\[
\Pr(S>y)\le L_H(y)+C e^{-arH}\overline G(y)+o_H(\overline G(y)).
\]
The lower bound \(\Pr(M>y)\ge\Pr(M_H>y)\) and the bound on the omitted tail sum finish by first letting \(y\to\infty\) and then \(H\to\infty\), since \(L(y)\ge\overline G(y)\). Two exceedances have probability \(o(\overline G(y))\) by the early pair bound and the late union bound. The proof never uses regularity under a fixed downward multiplicative change of threshold.

## 3. From the sum and its maximum to the killed workload

Let \(\mathcal X=(\theta I_{k,\theta})^{m/k}\), so \(\mathcal X>y\) with \(y=b^m\) is the event in (2). The pathwise upper bound
\(W(t)\le\sum_i J_i B_i\mathbf1_{\{T_i\le t\}}\) gives \(\mathcal X\le S\). Indeed for \(k\ge1\) apply Minkowski in \(L^k(\theta e^{-\theta t}dt)\); the \(i\)-th step has norm \(B_i e^{-\theta T_i/k}\). For \(0<k<1\) use \((\sum u_i)^k\le\sum u_i^k\) and integrate. Infinite sums follow by monotone convergence.

For a retained arrival, after its jump the workload cannot fall by more than elapsed time, including up to the first emptying. Thus \(W(T_i+u)\ge(B_i-u)_+\) for \(u\ge0\). The weighted \(L^k\) power mean of this ramp is at least \((B_i-C)_+\), \(C=1/(\theta m)\). For \(k\ge1\) use the ordinary mean and Jensen. For \(0<k<1\), \((1-v)_+^k\ge1-v\) gives the \(k\)-th power mean at least \(B_i^k(1-1/(\theta B_i))\); taking the \(1/k\)-th root and using \((1-z)^{1/k}\ge1-z/k\) proves the bound for \(B_i\ge1/\theta\), and the other cases are trivial. Therefore \(\mathcal X\ge\sup_{J_i=1} w_i(B_i-C)_+^m\). The unshifted and shifted maxima differ at the threshold in probability by at most
\[
\mathbb E\sum_i J_i\big[\overline F_B(b e^{\theta T_i/k})
                      -\overline F_B(b e^{\theta T_i/k}+C)\big]=o(L(b^m)).
\]
Here \(G\)'s long-tailedness implies that of \(B_0\): for \(0<m\le1\), \((z+C)^m-z^m\) stays bounded as \(z\to\infty\). The relative shift error in brackets is therefore uniformly vanishing at all arguments at least \(b\). This proves (2) and the one-exceedance assertion. For regularly varying tails, divide by \(\overline F_B(b)\) and apply (1), the uniform expected slab count, and dominated convergence to obtain (3). The same domination proves the stated rapid-tail specialization.

In particular for regularly varying service, conditional on the large area, the time of its unique large service has limiting law proportional to the expected busy-period arrival measure tilted by \(e^{-st}\). This follows directly from the one-exceedance equivalence and dominated convergence for each bounded continuous test of the time. The atom at time zero has mass \(1/C_s\) in the Poisson case.


## 4. The literal stationary-origin reading is also false

Take a stationary \(M/G/1\) queue, \(W_0=W(0)\), \(\tau_{\rm f}=\inf\{t\ge0:W(t)=0\}\), \(k=1\), and \(\overline F_B(b)=e^{-b^\beta}\) with \(1/2<\beta<1\). Choose any \(0<\lambda<1/\mathbb E B\), put \(b=\theta x\), and set
\[
I_{\rm f}=\int_0^{\tau_{\rm f}}e^{-\theta t}W(t)\,dt.
\]
Then the conjectured ratio on this convention tends to **zero**.

To see its numerator, take \(V=\sum_{i:T_i>0}e^{-\theta T_i}B_i\) over all Poisson arrivals after the stationary observation, with no killing. \(W_0\) is independent of this future input. The same pathwise bounds as in §3 give
\[
(W_0-1/\theta)_+\le\theta I_{\rm f}\le W_0+V.
\]
Our sum lemma, applied to every future arrival plus an independent dummy Weibull mark at zero, gives \(\Pr(V>b)=O(e^{-b^\beta})\). The Pollaczek–Khinchine transform gives \(W_0\) as the sum of a geometric number of i.i.d. equilibrium-service variables, so
\[
\Pr(W_0>b)\sim\frac{\lambda}{1-\rho}\int_b^\infty e^{-v^\beta}\,dv
       \sim \frac{\lambda}{\beta(1-\rho)} b^{1-\beta}e^{-b^\beta}.             \tag{7}
\]
For the transform, use the stationary service drift on \(e^{-uW}\) to get
\((u-\lambda(1-\widetilde F_B(u)))\mathbb E e^{-u W_0}=u(1-\rho)\), which is the asserted geometric transform. The equilibrium-service tail is subexponential, and the geometric-sum tail equivalence follows by fixed-order subexponentiality and the Kesten bound with \(1+\epsilon<1/\rho\). For completeness both Weibull tails here, with or without the equilibrium polynomial prefactor, are subexponential: in the central convolution with the smaller summand \(v\in[h,b/2]\), use \(v^\beta+(b-v)^\beta-b^\beta\ge(2-2^\beta)v^\beta\), and the polynomial density factor is absorbed by its integrable exponential as \(h\to\infty\). The case of both summands above \(b/2\) is exponentially smaller by \(2(b/2)^\beta>b^\beta\). Take \(h=o(b^{1-\beta})\) for the two endpoint terms. Since \(V\)'s tail is \(o(\Pr(W_0>b))\), their independent convolution has tail asymptotic to \(W_0\)'s: use an additive long-tail shift and the central-convolution bound exactly as in §2. Thus \(\Pr(I_{\rm f}>x)\sim\Pr(W_0>b)\).

For the denominator let \(P\) be the generic busy-period length. If \(Z(t)\) is total arriving work after its initial customer, then \(B_0>\sup_{0\le s\le t}(s-Z(s))\) suffices for \(P>t\). Moreover
\[
\sup_{0\le s\le t}(s-Z(s))=t-Z(t)+
             \sup_{0\le u\le t}(Z(t)-Z(t-u)-u).
\]
The last supremum is tight, since reversed compound-Poisson increments have the same law on \([0,t]\) as forward increments, with immaterial left/right values at jumps for the supremum, and \(\sup_{u\ge0}(Z(u)-u)<\infty\) almost surely by \(\rho<1\). The finite-variance compound-Poisson CLT, with strictly positive variance, now gives \(a,c>0\) such that for all sufficiently large \(t\),
\[
\Pr(P>t)\ge c\,\overline F_B((1-\rho)t-a\sqrt t).
\]
Indeed \(Z(t)-\rho t>2a\sqrt t\) has probability bounded below, and the tight term is at most \(a\sqrt t\) with probability tending to one; the initial \(B_0\) is independent. The square-root sensitivity of Weibull above \(1/2\) in busy-period asymptotics is classical (see [Denisov–Shneer, Remark 3.2](https://arxiv.org/abs/0712.0728)); the elementary bound above is all that is required here.

The regenerative cycle rate is \(\lambda(1-\rho)\), so \(\Pr(\tau_{\rm f}>t)=\lambda(1-\rho)\int_t^\infty\Pr(P>v)\,dv\), by the length of positions within each busy interval whose remaining time exceeds \(t\). Integrate just over \([t,t+1]\) at \(t=b/(1-\rho)\). Uniformly in that interval, \((1-\rho)v-a\sqrt v\le b-a'\sqrt b\) for fixed \(a'>0\), so the proposed right side is bounded below by \(c'\exp(c''b^{\beta-1/2})e^{-b^\beta}\). This dominates (7), proving the ratio-zero claim. In contrast, for regularly varying service in the stationary-origin \(M/G/1\) model the same numerator comparison gives the integrated-service tail, and integrating the generic busy-period equivalent gives the *same* leading term for the denominator. The generic Pareto refutation should not be transferred to that observation convention.
