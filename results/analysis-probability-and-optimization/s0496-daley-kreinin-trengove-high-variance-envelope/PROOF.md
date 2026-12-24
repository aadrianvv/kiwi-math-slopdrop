# Sharp high-variance envelope for deterministic-service two-moment queues

Normalize mean interarrival time to 1. Let \(0<\rho<1\) be the deterministic service time, and let the iid nonnegative interarrival time \(U\) have \(\mathbb EU=1\), \(\mathbb EU^2=A>1\). Write
\[
 {\cal M}_\rho(A)=\sup_U\mathbb EW(U),\qquad
 U_0=\begin{cases}A&\text{with probability }1/A,\\0&\text{otherwise},\end{cases}
\]
where \(W(U)\) is the stationary GI/D/1 waiting time, excluding service. The following high-variance result holds.

Let \(\gamma>0\) solve \(\rho\gamma=1-e^{-\gamma}\), and put \(\zeta=e^{-\gamma}\). At each fixed \(\rho\), as \(A\to\infty\),
\[
 \boxed{\displaystyle
 {\cal M}_\rho(A)=\frac{A}{\gamma}
         -\frac{\rho^2}{2(\rho-\zeta)}-\frac{\rho}{2}
         +O_\rho(A^{-1}).}                                            \tag{1}
\]
The quasi-Bernoulli \(U_0\) has exactly the same expansion and misses the supremum by \(O_\rho(A^{-1})\); the order of this error cannot be improved on the sequence \(A=n\rho>1\). Formula (1) is the sharp high-variance asymptotic envelope for the deterministic-service portion of Conjecture III, not a claim about its supremum over **all** variances.

**Primary scope and prior.** [Daley–Kreinin–Trengove (1992), §10.10, pp. 209–211](https://www.columbia.edu/~ww2040/8100F16/Daley_Kreinin_Trengove_1992.pdf#page=33) discuss the quasi-Bernoulli optimizer (Conjecture II) and the separate global ratio (Conjecture III). **Conjecture II was already refuted**, including atom-splitting at resonance and open dense failure, in [Evidence Press, 9 December 2026, Theorems 4.5 and 4.7](https://www.evidencepress.org/releases/worst-case-queueing-delay-two-moments/). That work also studies nearly regular arrivals and a finite-variance benchmark. [Van Leeuwaarden, arXiv:2612.14595v1, 9 December 2026](https://arxiv.org/abs/2612.14595) refutes the joint candidate by changing the service law. We credit both earlier results and make no novelty claim for deterministic-service conjecture refutation or the resonance-splitting mechanism. The contribution here is the **uniform large-variance expansion** over all admissible interarrival distributions at fixed load, and the sharp order of the quasi-Bernoulli deficit along a resonance sequence. The global ratio conjecture at finite variance is not answered. Chen–Whitt (2020) previously analyze the quasi-Bernoulli candidate ([§3](https://www.columbia.edu/~ww2040/Chen-Whitt2020Algorithms.pdf)).

## 1. Prior resonance perturbation and a uniform quantitative loss bound

We recall the earlier atom-splitting mechanism solely to obtain a uniform quantitative estimate needed in §4.

Lindley's representation and Spitzer's identity give, with \(U_i\) iid copies of \(U\),
\[
 S_j=j\rho-\sum_{i=1}^j U_i,\qquad
 \mathbb E W(U)=\sum_{j\ge1}j^{-1}\mathbb E(S_j)_+ .
                                                               \tag{2}
\]
The sum up to \(j=N\) is the expected waiting time of customer \(N\) when customer 0 finds an empty queue. The identities apply also to mass at zero (simultaneous customers taken in the iid interarrival order). For the bounded perturbations here, convergence and continuity locally in the laws also follow from a negative-drift Chernoff bound.

Fix \(A>1\). With small \(h>0\), first split the positive atom into \(A\pm h\) equally, leaving total positive probability \(p=1/A\). Call this intermediate law \(\widehat U_p\); replace the subscript by \(p'\) to indicate the same two positive values but probability \(p'\) in total. To keep both moments, our actual law \(U_h\) has atoms
\[
   0,\quad a_h-h,\quad a_h+h,\qquad
   a_h=\frac{A+\sqrt{A^2-4h^2}}2,\qquad p_h=\frac1{a_h},
\]
with positive mass split equally and the rest at zero. For small \(h\) all probabilities are feasible and \(a_h-h>0\); \(\mathbb EU_h=1\) and \(\mathbb EU_h^2=(a_h^2+h^2)/a_h=A\). Since \(a_h\le A\), \(U_h\le_{\rm st}\widehat U_{p_h}\), so the downward change of center cannot reduce the queue wait. The only correction that can reduce the wait compared with \(\widehat U_p\) is \(p_h-p=h^2/(A a_h^2)\).

Here is a uniform summation bound for that correction. Couple Bernoulli selectors using common uniforms and split signs using common fair independent coins. In replacing the \(j\) coordinates one at a time from \(p\) to \(p_h\) in (2), a single replacement can cost at most \((A+h)(p_h-p)\) times the probability that the sum of the **other** \(j-1\) increments exceeds \(-\rho\). Otherwise even the smaller interarrival at the replaced position cannot give a positive part. This event is independent of the changed-coordinate selectors, and the other increments are stochastically at most the increments with parameter \(p\). For any \(\lambda>0\) such that
\(q_h=\mathbb E\exp(\lambda(\rho-\widehat U_p))<1\),
the probability is at most \(e^{\lambda\rho}q_h^{j-1}\). The factor \(j\) from replacements cancels the \(1/j\) in (2), and hence at every finite or infinite horizon the total possible loss is at most
\[
    \frac{(A+h)e^{\lambda\rho}(p_h-p)}{1-q_h}.                   \tag{3}
\]
At fixed parameters some \(\lambda>0\) has \(q_0<1\) by negative drift, and \(q_h\) stays away from 1 as \(h\downarrow0\); thus (3) is \(O(h^2)\).

By conditional Jensen for the independent split signs, replacing the quasi-Bernoulli law by the intermediate split law weakly improves every summand of (2). The prior resonance comparison uses a horizon satisfying \(j\rho=kA\), when exactly \(k\) positive selectors give old positive part zero and a new positive part of order \(h\). The loss term (3) will be used with a parameter that depends on the large variance in §4. We do not present this fixed-parameter refutation as new.

## 2. Uniform Cramér and ladder-height bounds

For any admissible \(U\), if \(X=\rho-U\) has no positive increments then \(\mathbb EW=0\). Otherwise let \(\theta>0\) be the positive solution of \(\mathbb E e^{\theta X}=1\). This exists and is unique since \(X\le\rho\), the mean is negative, and the mgf tends to infinity and is strictly convex. Under the exponential tilt with increment law \(e^{\theta x}\mathbb P(X\in dx)\), the random walk has positive finite mean. Let \(H\in(0,\rho]\) be its first strict ascending ladder height. The successive ladder increments \(H_i\) are iid, by the strong Markov property. For \(u\ge0\), changing measure at the first strict passage \(T_u\), by summing over its finite discrete values under the tilted law, gives
\[
  \mathbb P(W>u)=\mathbb E_\theta e^{-\theta S_{T_u}}.
\]
The passage value for \(u\) between two consecutive strict records is the upper record of that pair (endpoints do not matter in integration). Integrating over \(u\) and then summing the tilted geometric series in iid ladder heights yields
\[
 \mathbb EW=\mathbb E_\theta\sum_{j\ge1}
               H_j e^{-\theta(H_1+\cdots+H_j)}
           =\frac{\mathbb E_\theta[H e^{-\theta H}]}
                   {\mathbb E_\theta[1-e^{-\theta H}]}.        \tag{4}
\]
This does not require a nonlattice assumption. As the ratio is a weighted average of \(h/(e^{\theta h}-1)\), it is at most \(1/\theta\). Taylor expansion in (4), dividing numerator and denominator by \(\mathbb E_\theta H\) and using \(H\le\rho\) to bound all higher moments by constants times \(\mathbb E_\theta H\), also gives the uniform small-\(\theta\) expansion
\[
 \mathbb EW=\frac1\theta-
             \frac{\mathbb E_\theta H^2}{2\mathbb E_\theta H}
                  +O_\rho(\theta).                             \tag{5}
\]

To compare roots, write \(\mathbb E_{\rm sb} f(Y)=\mathbb E[U f(U/A)]\) for the size-biased law of \(Y=U/A\). Its mean is 1, and with \(x=A\theta\) we have
\[
  A(1-\mathbb E e^{-xU/A})
    =\mathbb E_{\rm sb}\phi_x(Y),\qquad
  \phi_x(y)=\int_0^x e^{-vy}\,dv .
                                                               \tag{6}
\]
The function \(\phi_x\) is strictly convex on \([0,\infty)\) for \(x>0\). Jensen implies the right side is at least \(1-e^{-x}\), the value for \(U_0\). Thus \(U_0\) maximizes the Laplace transform and minimizes the positive root \(\theta\). Let \(x_0=A\theta_0\) be the scaled root for \(U_0\); it solves
\[
     A(1-e^{-\rho x_0/A})=1-e^{-x_0}.
\]
On every compact \(x\)-interval the left side tends to \(\rho x\). The nontrivial limiting intersection \(\gamma>0\) is simple, with derivative difference \(\rho-\zeta>0\); testing on each side and using uniqueness of the positive root gives \(x_0\to\gamma\). Taylor expansion, or the implicit function theorem in \(1/A\), gives
\[
 x_0=\gamma+\frac{\rho^2\gamma^2}{2(\rho-\zeta)A}+O_\rho(A^{-2}),
 \qquad
 \frac1{\theta_0}=\frac A\gamma-\frac{\rho^2}{2(\rho-\zeta)}
                      +O_\rho(A^{-1}).                          \tag{7}
\]

## 3. Stability of the near-extremizers at high variance

For \(U_0\) one has \(\mathbb E(U_0\wedge \rho)=\rho/A\). In general whenever the first tilted step is positive, \(H=\rho-U\), and when it is not positive \(\rho-H\le\rho\). Thus
\[
        \mathbb E_\theta[\rho-H]
             \le \mathbb E_\theta[U\wedge\rho]
             \le e^{\theta\rho}\mathbb E[U\wedge\rho].             \tag{8}
\]
For \(U_0\), this gives \(\mathbb E_{\theta_0}H^2/\mathbb E_{\theta_0}H
=\rho+O_\rho(A^{-1})\). It follows from (5) and (7) that \(U_0\) attains the expansion in (1).

For the uniform upper bound it is enough to consider \(U\)'s with \(\mathbb EW(U)\ge \mathbb EW(U_0)-1\); others already meet the claimed upper bound. For these \(U\), using (4) and \(\theta\ge\theta_0\) gives \(x=A\theta=\gamma+O_\rho(A^{-1})\), uniformly. At such an \(x\) the Jensen gap in (6) is
\[
    \Delta=\mathbb E_{\rm sb}\phi_x(Y)-\phi_x(1)
       =A(1-e^{-\rho x/A})-(1-e^{-x})=O_\rho(A^{-1}).
\]
Because the size-biased mean is 1, this gap is the expectation of the nonnegative tangent deficit \(\phi_x(Y)-\phi_x(1)-\phi'_x(1)(Y-1)\). For \(x\) in a fixed compact neighborhood of \(\gamma\) this deficit is bounded below by a positive constant on \(0\le Y\le1/2\), by strict convexity and compactness. Therefore
\[
 \mathbb E[U\wedge\rho]\le \mathbb E[U\,\mathbf1_{U\le A/2}]
                         +\rho\mathbb P(U>A/2)=O_\rho(A^{-1});
\]
the probability term uses \(\mathbb EU=1\). From (8) and (5), \(\mathbb EW=1/\theta-\rho/2+O_\rho(A^{-1})\le1/\theta_0-\rho/2+O_\rho(A^{-1})\), proving (1). This proof is uniform over unbounded arrival distributions with the stated first two moments.

For comparison to the exact normalized conjecture, the formula reads
\[
 {\cal M}_\rho(A)=\frac{A-1}{\gamma}-\kappa_\rho+O_\rho(A^{-1}),\qquad
 \kappa_\rho=\frac{\rho}{2}+\frac{\rho^2}{2(\rho-\zeta)}
                                    -\frac1\gamma>0 .
\]
Indeed \(1/\gamma=\rho/(1-\zeta)\), and the sign reduces to \(2\rho<1+\zeta\), the strict inequality between the logarithmic and arithmetic means of 1 and \(\zeta\). In particular, the ratio \({\cal M}_\rho(A)/(A-1)\) approaches \(1/\gamma\) from below for all sufficiently large variances. Multiplying by \(2(1-\rho)\) gives the conjectured constant in (10.17) in this limit. Its possible exceedance at finite variance is not addressed.

## 4. The order of the quasi-Bernoulli error on a resonance sequence

Fix \(\rho\) and let \(A=n\rho\to\infty\) through integers \(n\) indexing the resonance, so the one-positive-selector event in the \(n\)-th summand of (2) gives a gain
\[
    \frac{h}{2n}\,n A^{-1}(1-A^{-1})^{n-1}
                      \ \ge\ c_\rho h/A
\]
for all sufficiently large \(A\). Fix \(0<x<\gamma\) and use \(\lambda=x/A\) in (3). Uniformly for \(0<h\le1\), the mgf there is
\[
  q_h=e^{\rho x/A}\left[1-\frac{1-e^{-x}\cosh(xh/A)}{A}\right]
          =1-\frac{1-e^{-x}-\rho x}{A}+O_\rho(A^{-2}),
\]
and the coefficient \(1-e^{-x}-\rho x\) is positive. Moreover \(p_h-p\le4h^2/A^3\) for large \(A\). Thus (3) is at most \(C_\rho h^2/A\). A fixed sufficiently small \(h>0\) gives a strict gain at least \(c'_\rho/A\) on this sequence. By (1) and the matching expansion for \(U_0\), this is the correct order along these resonant moment parameters.
