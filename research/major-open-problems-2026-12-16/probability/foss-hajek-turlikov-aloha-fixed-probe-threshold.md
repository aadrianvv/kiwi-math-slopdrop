# The strict load threshold for the slow-step success-only ALOHA protocol

Let \(A_2(C,h,\beta)\) be the second class of Foss–Hajek–Turlikov, [*Doubly Randomized Protocols for a Random Multiple Access Channel with “Success–Nonsuccess” Feedback*, 2016, §4, pp. 158–159](https://hajek.ece.illinois.edu/Papers/FossTurlikovHajek15.pdf#page=9). Incoming counts are iid nonnegative integers of finite mean \(\lambda>0\). Fix any \(C>0\), \(0<\beta<1\), and an admissible \(h\in{\cal H}\) satisfying in addition \(h(s)=o(\sqrt s)\). Define
\[
 z_\beta=\frac{\log(1/\beta)}{1-\beta}>1,\qquad
                 \lambda_\beta=z_\beta e^{-z_\beta}.
\tag{1}
\]

**Theorem.** If \(\lambda<\lambda_\beta\), the chain satisfies the compact-set positive recurrence criterion of Definition 1 in the paper, from every initial state. There is one explicit \(h\) of the stated subclass, depending only on \(C\), for which the chain has an aperiodic positive recurrent communicating class accessible from every state, and converges in total variation to its unique invariant law for every \(\lambda<\lambda_\beta\). If \(\lambda>\lambda_\beta\), **every** \(h\) in the stated subclass yields \(N_t+S_t\to\infty\) almost surely from every initial state. No assertion is made at equality or for general \(h\) larger than the stated scale. The recurrence criterion alone for arbitrary real \(h\) is not an irreducibility or total-variation claim.

This gives the positive part and disproves the blanket negative part of the **printed Conjecture 1** in its actual quantifiers. The print version asks for some \(h\) to stabilize all \(\beta>\beta_2,\ \lambda<\lambda_0\) for a suitable \(C,\beta_2\), but says every \(h\) is unstable whenever either \(\beta<\beta_2\) or \(\lambda>\lambda_0\). The function \(\lambda_\beta\) is continuous strictly increasing from \(0\) to \(1/e\), so the indicated stable rectangle exists with the same reset \(h\). For **any** proposed \(C>0,\beta_2\in(0,1)\) and \(0<\lambda_0<1/e\), choose \(\beta>\beta_2\) close enough to 1 and \(\lambda\in(\lambda_0,\lambda_\beta)\), or take \(\beta<\beta_2\) and \(0<\lambda<\min(\lambda_0,\lambda_\beta)\); the same reset construction is stable. Both are counterexamples to the blanket statement, already for Poisson input. The [arXiv version, §4](https://arxiv.org/pdf/1304.7626v3#page=9) instead says *any* \(h\) in its positive part; the assertion here about stability for a reset \(h\) is not that stronger assertion. The paper's Theorem 1 is about the different class \(A_1\) with constant steps. The condition \(h\varepsilon^2\to\infty\) belongs to \(A_3\) only, not this fixed-\(\beta\) class. Targeted searches found no exact prior theorem for (1) in \(A_2\). 

## 1. Rates, axes, and a mean-drift estimate

In a slot beginning at \((n,s)\), the fair controller bit chooses either \(\beta/s\) or \(1/s\). Denote the unconditional probabilities of a success on the smaller or larger probe by \(j_+(n,s)=Q(n,\beta/s)/2\), \(j_-(n,s)=Q(n,1/s)/2\), with \(Q(n,p)=np(1-p)^{n-1}\) interpreted binomially, and put \(j=j_++j_-\), \(d=j_+-j_-\). The next backlog is \(n-J+A\) for success indicator \(J\) and fresh arrival count \(A\); the estimator adds \(C\) on failure and adds \(\pm h(s)\) on the indicated success. Indeed \(s-h(s)\ge1\) by the defining monotonicity of \(s-h(s)\) and \(h(1)=0\). Thus the one-step drift vector is
\[
   (a_{n,s},b_{n,s})=\big(\lambda-j,\ C(1-j)+h(s)d\big).
\tag{2}
\]
For \(z=n/s\) and \(g(z)=ze^{-z}\), uniformly on compact \(z\)-ranges as \(s\to\infty\),
\[
 j\to j(z):=\frac{g(\beta z)+g(z)}2,\qquad
 d\to d(z):=\frac{g(\beta z)-g(z)}2 .
\]
This is the standard binomial-to-Poisson limit; uniformity follows by taking any subsequence with \(z\) convergent. We use \(j(z_\beta)=\lambda_\beta\), with \(d(z)<0\) on \(0<z<z_\beta\) and \(d(z)>0\) on \(z>z_\beta\). For the low axis, \(j(n,s)\le z\), and \(d(n,s)\le0\) when \(s\) is large and \(z\le z_\beta-\delta\), for any fixed \(\delta>0\). For the latter assertion when \(s>1,n\ge1\), the success ratio is
\[
  j_+/j_-=\beta\left(\frac{s-\beta}{s-1}\right)^{n-1},
\]
whose switching value of \(n/s\) tends to \(z_\beta\); \(n=0\) has no successes. The same ratio and \(\log((s-\beta)/(s-1))\ge(1-\beta)/s\) give \(d(n,s)\ge0\) whenever \(z\ge z_\beta+1\), uniformly in \(s>1\); at \(s=1\) and \(n\ge2\) the larger probe has zero success probability. Uniformly in all \(s\ge1\), \(\sup_{n/s\ge R}j(n,s)\to0\) as \(R\to\infty\), since both probes have \(np\ge\beta R\) and \(Q(n,p)\le e\,np\,e^{-np}\) for \(n\ge1\).

Both Lyapunov functions below have the form \(L(n,s)=s\phi(z)\), with an affine profile near each axis (an affine function of \(z\) means a linear function of the state). Write \(r(z)=\phi(z)/z\) for \(z>0\), and denote the estimator coefficient \(L_s\) by \(H(z)\). Then
\[
            r'(z)=-H(z)/z^2,\qquad L_n=r(z)-H(z)/z .
\tag{3}
\]
We specify \(H\) smoothly and integrate (3) with \(r=1\) on a chosen central interval where \(H=0\).

Such homogeneous functions have bounded gradient and Hessian of size \(O((n+s)^{-1})\) off the origin. The mean step remainder in the drift identity
\[
          \mathbb E\Delta L=L_n a_{n,s}+L_s b_{n,s}+o(1)
\tag{4}
\]
tends uniformly to zero as \(n+s\to\infty\). In fact \(|\Delta S|\le C+h(s)=o(\sqrt{n+s})\) uniformly there, using compact boundedness of \(h\), and \(|\Delta N|\le1+A\). On \(A\le\sqrt{n+s}\) the whole Taylor segment stays at comparable total size and the remainder expectation is \(O(\mathbb EA/\sqrt{n+s})+o(1)\), by \(A^2\le A\sqrt{n+s}\) and \(h(s)^2=o(n+s)\). On its complement the bounded gradient bounds the remainder by a constant times \(1+A+C+h(s)\); finite first moment gives \(o(1)\), also for the \(h(s)\) term by the same tail bound. No moment above the first is needed.

## 2. Below the threshold: an inward homogeneous Lyapunov function

Choose \(0<a_0<a_1<z_\beta<b_1<b_0\) so that \(\lambda-j(z)\le-2\eta<0\) on \([a_0,b_0]\). Use \(H=0\) on \([a_1,b_1]\) and \(r=1\) there.

On the low side let \(H=1\) on \(0\le z\le\epsilon\), smoothly taper to the fixed \(0<h_0<1\) by \(2\epsilon<a_0\), maintain \(h_0\) up to \(a_0\), then smoothly taper to zero at \(a_1\), with \(H>0\) for \(z<a_1\). Take \(h_0<a_0/2\) and \(Ch_0<\eta/4\). By (3), \(r(z)=1+\int_z^{a_1}H(u)u^{-2}du\) below \(a_1\). In particular \(L=s-Bn\) on \(z\le\epsilon\), with
\[
       B=1/\epsilon-1-\int_\epsilon^{a_1}H(u)u^{-2}du
             \ \ge\ (1-h_0)/(2\epsilon)-1.
\]
Take \(\epsilon\) sufficiently small that \(B>4C/\lambda\) and \(\epsilon<\lambda/4\). In this low-axis regime \(s\to\infty\), \(b_{n,s}\le C\), \(a_{n,s}\ge3\lambda/4\), so (4)'s directional term is strictly negative uniformly. In \([\epsilon,a_0]\), \(H>0\) and \(d(z)<0\) are bounded away from zero in their signs, so the \(h(s)\) term gives uniform negative drift for large state. On \([a_0,a_1]\), we have \(L_n=r-H/z\ge1/2\), \(a_{n,s}\le-\eta\) eventually, and the adverse estimator contribution is at most \(Ch_0\). On the flat band the backlog drift alone is negative.

Above \(b_1\), let \(H=-U-B_R W\), with \(U\) smooth, strictly positive above \(b_1\), zero on and below it, bounded by 1 and ultimately 1. Let \(W\) be zero below a sufficiently large \(Z>b_0\), between 0 and 1 above, and ultimately 1, smoothly. Now \(r(z)=1+\int_{b_1}^z[U(u)+B_RW(u)]u^{-2}du\), so \(L_n\ge1\). On \([b_1,b_0]\) the estimator contribution is nonpositive eventually and service gives negative drift. On every fixed compact range separated from \(b_1\) above \(b_0\), the \(h(s)d(n,s)\) term gives uniform negative drift for large state. Near the high axis the function is exactly \(L=A_Rn-D_Rs\), with
\[
 D_R=1+B_R,\qquad
 A_R=1+\int_{b_1}^\infty[U(u)+B_RW(u)]u^{-2}du .
\]
Choose \(Z\) large and then \(B_R\) large, so that \(A_R\lambda<D_RC/2\); the ratio \(A_R/D_R\) has limit at most \(1/Z\). For sufficiently large \(z\), uniformly in \(s\), \(j\le1/4,\ d\ge0\), so \(b_{n,s}\ge3C/4\) and the directional term is at most \(-D_RC/4\). The cutoffs here are fixed before letting the state diverge. The angular profile is positive on the entire normalized quadrant (both axes are positive and \(L\ge n\) elsewhere), so \(L\asymp n+s\). By (4) the drift is bounded above by a strictly negative constant outside some compact rectangle. Stopping the mean-drift inequality gives finite expected time to hit that rectangle. From within it the expected first-step \(L\) is uniformly bounded, yielding bounded expected return time there as well. Repeated application gives infinitely many visits almost surely.

For a stable communicating class in the total-variation sense, choose any \(0<\alpha<1/2\) and let \(h\) be the piecewise-linear interpolation on the \(C\)-grid \(1+kC\) of the values
\[
   h(1+kC)=Ck\ (0\le k\le2),\qquad
   h(1+kC)= C\big(2+\lfloor(k-2)^\alpha\rfloor\big)\ (k\ge2).
\tag{5}
\]
The slopes lie in \([0,1]\), so both \(h\) and \(s-h(s)\) are nondecreasing and unbounded and \(h(s)=O(s^\alpha)=o(\sqrt s)\). It resets the estimator to \(1\) on a larger-probe success at any \(s\in[1,1+2C]\), and all transitions from that anchored grid stay in the grid. For the integer-estimator reading, take integer \(C\) and an integer start.

The atom \((0,1)\) is accessible from every state. Since \(\lambda<1\), zeros and some positive integer \(m\) each have positive arrival probability. First obtain a positive backlog by a failure followed by \(m\) arrivals if needed. At \(s>1+2C\), use larger-probe successes with \(m\) arrivals, keeping a positive backlog and lowering \(s\) by at least \(C\) each time. In the reset interval, if \(s\le1+C\) first use one failure and \(m\) arrivals; this places \(s\) in \([1+C,1+2C]\). A larger success at \(s\in[1+C,1+2C]\) resets to \(1\). At \(1\), smaller-probe successes with zero arrivals drain the backlog without changing the estimator. Over any bounded rectangle the path lengths and their positive probabilities are uniformly bounded in the needed directions: every prescribed larger-probe success uses \(s\ge1+C\), and all backlogs and estimators on these bounded trials are bounded. After a failed bounded trial, the expected \(L\) cost is uniformly bounded by the finite arrival mean, and the Foster estimate controls the cost of the next trial. Thus the atom is reached in finite expectation and is positive recurrent. From the atom, one or two failures, with \(m\) arrivals only on the last one, followed by a reset success and then smaller-probe drain, with zero arrivals on all the successes, give returns of lengths \(m+1,m+2\). The class is aperiodic. After entering it the state space is countable; ordinary irreducible-chain convergence in total variation from that class extends to every original start by the a.s. finite entrance. No claim is made that transient estimator states belong to the class.

## 3. Above the threshold: a genuine escape function

Now choose \(0<a_0<a_1<z_\beta<b_1<b_0\) where \(\lambda-j(z)\ge2\eta>0\). Choose \(0<\zeta_0<\zeta_1<a_0\) with \(\zeta_1<\lambda/2\). Define \(V=s\phi(z)\) by (3), again with \(r=1\) and \(H=0\) on \([a_1,b_1]\). Set \(H=0\) also for \(z\le\zeta_0\); choose \(H<0\) in \((\zeta_0,a_1)\), \(H>0\) for \(z>b_1\), and take \(H\) smooth and eventually constant positive. Bound \(|H|\) by a sufficiently small \(\kappa>0\). Integration from the flat band gives \(r\asymp1\) and \(V_n\ge1/2\) everywhere if \(\kappa/\zeta_0\) is small. In particular \(V\asymp n\), not \(n+s\); the low branch is a fixed positive multiple of \(n\).

For \(z\le\zeta_1\) or \(z\in[a_0,b_0]\) we have positive backlog drift, uniformly at large state. Below \(z_\beta\) in these ranges, \(H b_{n,s}\ge-\kappa C\) because \(H\le0\) and the signed probe bias helps; above \(z_\beta\), \(H\) is zero or the estimator drift is nonnegative eventually. Thus \(\kappa\) can be chosen so that the directional term is uniformly positive throughout these good-service-drift ranges. For the compact remaining portions below and above the central band, the sign of \(H\) agrees with the sign of \(d(z)\) and is bounded away from zero, so (2) dominates any bounded adverse backlog drift. At sufficiently large \(z\), \(j\) is uniformly small and \(d\ge0\); both contributions are nonnegative and the backlog contribution is strictly positive. Therefore (4) gives \(\mathbb E\Delta V\ge c>0\) outside some compact rectangle, in particular at sufficiently large \(V\).

Here is the necessary escape estimate despite arbitrary positive arrival jumps and the \(V\asymp n\) scaling. Put \(v=V(n,s)\). If \(z\ge\zeta_0/2\), \(s=O(v)\); the estimator's contribution to the single-step variation is bounded by \(O(1+h(s))=o(\sqrt v)\) uniformly as \(v\to\infty\). If \(z<\zeta_0/2\), \(s\to\infty\) and at fixed \(n\) every permitted estimator jump leaves the point in the low affine \(V=\mathrm{const}\cdot n\) region; thus the estimator contribution with \(n\) held fixed is zero. Decompose the variation by changing \(s\) first, then \(n\). The latter derivative is bounded above and below by positive constants. Consequently the negative variation is bounded by \(o(\sqrt v)+O(1)\) uniformly, and the positive part is bounded by \(C'(A+1)+o(\sqrt v)\). If \(\Delta V\le v/2\), the derivative lower bound ensures \(A=O(v)\); hence
\[
     \mathbb E[(\Delta V)^2;\ \Delta V\le v/2]=o(v),
\]
using \(v^{-1}\mathbb E[A^2;A\le C''v]\to0\) by dominated convergence against the integrable \(A\), and the estimator bound. On \(\Delta V>v/2\) we have \(A\ge c'v\), giving \(\mathbb E[|\Delta V|;\Delta V>v/2]=o(1)\). Apply \(f(v)=(1+v_+)^{-1/2}\). For moderate jumps a Taylor error of \(O(v^{-5/2})o(v)\) is \(o(v^{-3/2})\); on the large positive jumps the actual change is nonpositive and the omitted linear expectation is \(O(v^{-3/2})o(1)\). Thus \(\mathbb E\Delta f(V)\le f'(v)c+o(v^{-3/2})<0\) for sufficiently large \(v\). Stopping the bounded inverse supermartingale gives
\[
        \mathbb P_v(\text{ever reach }V\le M)\le f(v)/f(M)
               \qquad(v>M,\ M\text{ above cutoff}).
\tag{6}
\]
The subscript here denotes the full starting state with \(V\)-value \(v\), not a claim that the coordinate alone is Markov.

For an arbitrary bounded rectangle choose \(M\) above its supremum of \(V\), and choose a fixed large \(v_1\) with \(f(v_1)/f(M)\le1/2\). From any state in the rectangle one can force \(V\ge v_1\) in a bounded number of steps with probability uniformly bounded below. For this use rounds of a smaller-probe failure then a larger-probe success, with \(m\) arrivals after both slots for a fixed supported \(m\ge1\). The backlog increases by \(2m-1\) each round. The estimator stays uniformly bounded throughout these trials: once its post-failure value is above a fixed height where \(h\ge C\), the pair of steps cannot increase the estimator, and below that height the round is bounded. The larger-probe success always uses \(s\ge1+C\) and a positive backlog; thus all events in this fixed length trial have uniformly positive probability. Afterward (6) gives probability at least \(1/2\) to avoid the rectangle forever. At visits separated by at least the trial length plus one, the strong Markov property now gives a geometric bound on the number of further separated visits. Hence there are finitely many visits to every bounded rectangle almost surely, which is the stated transience.

Finally \(\beta\mapsto z_\beta\) decreases strictly from infinity to \(1\), e.g. \(z_\beta=\int_0^1[\beta+(1-\beta)t]^{-1}dt\). Since \(g\) decreases on \((1,\infty)\), the claims about \(\lambda_\beta\) and the printed conjecture follow. This is a strict phase diagram on the slow-step subclass, not an equality-case or all-\({\cal H}\) theorem.
