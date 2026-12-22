# The sharp DeBlassie–Smits tug-of-war wedge angle, with and without noise

Research draft, 18 December 2026. Independently checked internally; not externally peer reviewed.

Let \(W_\eta=\{r>0,\ |\theta|<\eta/2\}\subset\mathbb R^2\), \(0<\eta<2\pi\), with Player I trying to prolong the game and Player II trying to end it. In the noisy DeBlassie–Smits model for each \(1<p<\infty\) the critical angle is
\[
 \eta_p=\pi\left(1-\sqrt{\frac{p-1}{2p}}\right).
 \tag{1}
\]
In their separate, literal *fixed-length* noiseless model the critical angle is
\[
 \eta_\infty=\pi(1-1/\sqrt 2).
 \tag{2}
\]
More precisely, in either model, for each strictly supercritical angle and each step size \(\varepsilon>0\), there is a deep axial starting point and **one deterministic Borel strategy**, chosen independently of Player II's strategy, with infinite expected duration against every Player II. This gives the missing upper bound on the critical angle. No assertion at equality of angles is needed for (1)–(2), and none is made here. The prescribed max–min distance strategy pair of the noiseless paper is a different question.

**Primary scope.** DeBlassie–Smits, *The expected time to end the tug-of-war in a wedge*, PTRF 155 (2013), 347–378, online 2011, [published p.351, after Theorem 1.5](https://link.springer.com/content/pdf/10.1007/s00440-011-0400-5.pdf#page=5), explicitly conjectures (1); this is also [the July 2010 arXiv v1, PDF p.6](https://arxiv.org/pdf/1007.0738v1#page=6). Their Theorem 1.1 gives the subcritical direction, and their published Theorem 1.3(ii) asks only for arbitrarily small step sizes and corresponding starts and strategies against each opponent above the threshold. Their [2013 noiseless paper, Theorems 1.2 and 1.4, and §2](https://www.sciencedirect.com/science/article/pii/S0304414913001816) proves only \(\pi(1-1/\sqrt2)\le\eta_\infty\le\pi/3\), with the same threshold interpretation, but under fixed step length and observed coin flips.

## 1. The exact two game models

In the noisy model [published §2, pp.352–353](https://link.springer.com/content/pdf/10.1007/s00440-011-0400-5.pdf#page=6), the winner of an independent fair toss chooses \(v\) with \(|v|\le\varepsilon\), and the displacement is \(v+Z\) with conditional law \(Z\sim\mu_v\). The base law \(\mu\) is compactly supported, mean zero, and invariant under orthogonal maps fixing the first axis vector. The law \(\mu_v\) is the pushforward of \(\mu\) by rotation and multiplication by \(|v|\) sending the first unit vector to \(v\). In particular **\(\mu_0=\delta_0\)**. Write \(C_{11},C_{22}\) for longitudinal and transverse variances, \(a=C_{22}>0\), \(p=(1+C_{11}+C_{22})/C_{22}\), and \(\alpha=1+\sup_{z\in\mathrm{supp}\,\mu}|z|\). Each ordinary step is bounded by \(\alpha\varepsilon\). If within distance \(\alpha\varepsilon\) of \(\partial W_\eta\) at the beginning of a turn, the prescribed boundary-ending move follows. The listed history includes the moves \(v_j\) and positions but need not include the realized coin flips.

In the 2013 noiseless model, **each winner's move has length exactly \(\varepsilon\)**. There is no \(Z\); the game ends on hitting or crossing the boundary and §2 expressly records the coin flips. For estimates below set \(\alpha=1\) in this model. All nonterminal moves in the proof occur well inside the wedge, so its precise boundary-ending rule causes no ambiguity.

For smooth \(u\) with nonzero gradient define \(L_pu=\Delta u+(p-2)\Delta_\infty u\) in the noisy model, where \(\Delta_\infty u=\widehat{\nabla u}^{\,T}D^2u\,\widehat{\nabla u}\); for the noiseless proof write \(L_\infty=\Delta_\infty\). The factor \(1/p\) in the source's noisy normalized Laplacian is immaterial to signs.

## 2. A smooth, strictly subharmonic inner-sector barrier of degree below two

We give the homogeneous calculation, including for \(1<p<2\). For finite reference exponent \(P>1\) and degree \(1<\lambda<2\), seek \(U(r,\theta)=r^\lambda f(\theta)\), \(f(0)=1,f'(0)=0\), \(L_PU=0\), even and positive until its first zero. Set \(u=-f'/(\lambda f)\) for \(\theta\ge0\) while \(f>0\). The radial-orthonormal gradient is \(r^{\lambda-1}(\lambda f,f')\) and the Hessian is \(r^{\lambda-2}\left(\begin{smallmatrix}\lambda(\lambda-1)f&(\lambda-1)f'\\(\lambda-1)f'&f''+\lambda f\end{smallmatrix}\right)\). Substituting gives
\[
 \frac{du}{d\theta}
 =\frac{(1+u^2)((P-1)\lambda(1+u^2)-(P-2))}{1+(P-1)u^2}.
\]
It is positive; separation, \(f=\exp(-\lambda\int_0^\theta u)\), and even reflection determine the smooth positive profile. Its first zero is at half-angle
\[
 A_P(\lambda)=\int_0^\infty
 \frac{1+(P-1)u^2}{(1+u^2)((P-1)\lambda(1+u^2)-(P-2))}\,du
 =\frac\pi2\left[1+\frac{(P-1)(1-\lambda)}
 {\sqrt{(P-1)\lambda((P-1)\lambda-(P-2))}}\right].
 \tag{3}
\]
The partial fractions have numerators \(1\) and \((P-1)(1-\lambda)\). At large \(u\), \(d\theta/du=(\lambda u^2)^{-1}(1+O(u^{-2}))\), so \(f\sim c/u\) and \(f'=-\lambda u f\to-\lambda c\ne0\). The angular ODE for \(f''\) is smooth wherever \((f,f')\ne(0,0)\) (the coefficient after multiplication by the gradient norm squared is \(\lambda^2 f^2+(P-1)f'^2\)); hence \(f\) is smooth through either endpoint. In particular \(\lambda^2 f^2+f'^2\) is bounded away from zero on the closed reference wedge at radius one. This is the classical homogeneous-sector construction; see [Aronsson 1986](https://doi.org/10.1007/BF01172152) for the \(P>2\) antecedent and [Lundström–Singh, arXiv:2111.02721, Lemma 3.1](https://arxiv.org/abs/2111.02721) for general sector exponents. We use it to obtain a discrete exit-time bound, not a new continuum sector exponent.

For a noisy game set \(P=p\). Formula (3) is decreasing and continuous in \(\lambda\) around 2 and \(2A_p(2)\) is (1). Choose \(\lambda<2\) close enough to 2 that the closed reference wedge of angle \(2A_p(\lambda)\) is angularly contained in \(W_\eta\). For the noiseless game choose finite \(P>2\) sufficiently large that \(2A_P(2)<\eta\), which is possible by its limit (2); again choose \(\lambda<2\) sufficiently close to 2. The same calculation gives
\[
 \Delta U=(P-2)\lambda(1-\lambda) f r^{\lambda-2}
             \frac{1+u^2}{1+(P-1)u^2},\qquad
 \Delta_\infty U=\lambda(\lambda-1) f r^{\lambda-2}
             \frac{1+u^2}{1+(P-1)u^2}>0
 \tag{4}
\]
in the reference wedge for \(P>2\). Thus the noiseless proof uses a smooth finite-\(P\) profile with a favorable infinity-Laplacian sign, not an infinity-harmonic profile singular on the axis.

Choose \(1<\gamma<2/\lambda\), put \(\beta=\lambda\gamma<2\), \(V=U^\gamma\), and write \(L\) for the appropriate game operator. By the power rule, \(LV\ge c r^{\beta-2}f^{\gamma-2}\). The additional positive term beyond \(\gamma U^{\gamma-1}LU\) is \(\gamma(\gamma-1)U^{\gamma-2}|\nabla U|^2\) times \(p-1\) for finite \(p\), and times 1 at infinity. Also
\[
 |\nabla V|\ge c r^{\beta-1}f^{\gamma-1},\qquad
 |D^2V|\le C r^{\beta-2}f^{\gamma-2}.
\]
To make a stopping side strictly interior to the actual wedge, use
\[
 w=r^\beta(f^\gamma-\delta)
\]
for fixed sufficiently small \(\delta>0\). On the closed angular buffer \(f^\gamma\ge\delta/2\), subtracting \(\delta r^\beta\) changes the gradient by at most \(C\delta r^{\beta-1}\) and its normalized direction by at most \(C\delta f^{1-\gamma}\le C'\delta^{1/\gamma}\); the Hessian changes by at most \(C\delta r^{\beta-2}\). The resulting error in \(L\), including the direction dependence of the infinity term, is at most \(C(\delta+\delta^{1/\gamma}) r^{\beta-2} f^{\gamma-2}\) since \(0<f\le1\). Therefore on this buffer
\[
 Lw\ge c' r^{\beta-2},\quad |\nabla w|\ge c_\delta r^{\beta-1},
 \qquad |D^j w|\le C_\delta r^{\beta-j}\ (j=2,3).
 \tag{5}
\]
The active inner sector is \(f^\gamma>\delta\), whose boundary has positive angular room both inside the buffer and inside the actual wedge.

## 3. From the barrier to a discrete radial crossing

In the active sector at radius \(r\ge r_0\), take \(r_0/\varepsilon\) sufficiently large (depending on the profile and the bounded noise scale), so that every allowed next displacement stays in the angular buffer and comparable radii, and no forced boundary move can occur. When Player I wins choose \(+\varepsilon e\), \(e=\widehat{\nabla w}\). For a candidate \(v\), the noisy conditional mean increment in \(w\), before averaging the fair coin, is
\[
 \nabla w\cdot v+\tfrac12 A(v):D^2w+O(\varepsilon^3r^{\beta-3}),\qquad
 A(v)=a\big(|v|^2\mathrm{Id}+(p-2)vv^T\big).
\]
The matrix is the second moment of the total displacement: \(\mu_v\) has zero mean, with the specified rotated covariance. For the noiseless game the same formula holds with \(A(v)=vv^T\). A uniform lower bound against each other move \(z\), not only \(z=-\varepsilon e\), follows as follows. Relative to \(z_0=-\varepsilon e\), the linear slack is at least \(|\nabla w||z-z_0|^2/(2\varepsilon)\), using \(|z|\le\varepsilon\). The possible quadratic loss is bounded by \(C\varepsilon |D^2w||z-z_0|\), so completing the square costs at most \(C\varepsilon^3 |D^2w|^2/|\nabla w|=O(\varepsilon^3 r^{\beta-3})\). Averaging the two baseline moves therefore gives expected increment at least
\[
 \tfrac12 a\varepsilon^2 L_pw-O(\varepsilon^3 r^{\beta-3})
\]
in the noisy game, and the same bound with \(a=1,L_\infty\) noiselessly. Increase \(r_0/\varepsilon\) once more to make this nonnegative by (5). This is the standard gradient one-step calculation of [Peres–Sheffield, arXiv:math/0607761, Lemma 2.3](https://arxiv.org/abs/math/0607761), here with homogeneous uniform errors and exact legal moves.

Subtract the constant \(r_0^\beta\) from \(w\), calling the result \(\widetilde w\). Choose a fixed deep axial \(x_0\) so that \(\widetilde w\) is at least \(c_0>0\) throughout \(B(x_0,3\alpha\varepsilon)\), contained in the active region \(r>r_0\), and later pick \(R\) larger than all these starting radii. Stop the gradient phase at the first \(r\le r_0\), \(f^\gamma\le\delta\), or \(r\ge R\). Every landing position is still in the angular buffer and well away from the true boundary; this follows from the choice of \(r_0/\varepsilon\) for all steps taken *from* the active region. At a finite stop not reaching \(R\), \(\widetilde w\le0\). For \(r\ge R\) at the stop, \(\widetilde w\le(R+\alpha\varepsilon)^\beta\). The stopped submartingale is uniformly bounded at this scale (both above and below). At time \(n\) its expectation is at least \(c_0\). Consequently letting \(n\to\infty\) gives
\[
 \Pr(\text{finite stop reaching }R)+\Pr(\text{gradient phase never stops})
 \ge c_0(R+\alpha\varepsilon)^{-\beta}.
 \tag{6}
\]
Here one uses \(\Pr(\sigma>n)\downarrow\Pr(\sigma=\infty)\) and bounds the contribution of every nonradial finite stop from above by zero; no integrability of the stop is assumed. At finite radial success the distance to the *actual* boundary is at least \(c_1R\), as the whole buffer has a fixed angular gap to it, including for actual wedges wider than a half-plane.

## 4. Ball residence under an adversarial opponent

From a position at distance at least \(c_1R\) from the true boundary, Player I can ensure a uniform positive probability of surviving \(\lfloor c_2R^2/\varepsilon^2\rfloor\) additional turns, for \(R/\varepsilon\) large. The argument is the standard cancellation idea (see [Attouchi–Luiro–Parviainen, arXiv:1904.05147, §3](https://arxiv.org/abs/1904.05147) in a related game), with the following precise implementations.

In the noisy game, maintain a stack of uncanceled opponent vectors, initially empty. Player I's prescribed vector is the negative of the last stack vector, or zero when empty. After a move, if the *observed vector* equals that prescribed vector, remove the last vector if any; otherwise push the observed vector. This works without recorded coin outcomes: if an opponent mimics the prescribed vector, it cancels exactly as an I move would. The sum of all chosen vectors is exactly the sum of the stack. The stack length is bounded pathwise by the reflected walk that increments at each true II win and decrements, truncated at zero, at each true I win. Writing \(S_j\) for the corresponding fair signed coin sum, this reflected walk is bounded through time \(m\) by \(2\max_{j\le m}|S_j|\). The noise sum is independently not required: it is a martingale with conditionally centered increments bounded by \((\alpha-1)\varepsilon\). Stopping these increments at entry to the boundary strip gives the same martingale second-moment bound \((\alpha-1)^2\varepsilon^2 m\).

In the fixed-length noiseless model, the coins are observed, the inverse stack move has length \(\varepsilon\), and, on I wins with the stack empty, alternate the two opposite full-length moves along a fixed axis. The net contribution from these empty-stack moves is bounded by \(\varepsilon\) and the same stack estimate holds. No zero/no-shortened move is used in this model.

In either implementation, apply Doob's maximum inequality to the squared norms of the coin-sum and noise martingales through time \(m\). For \(m=\lfloor c_2R^2/\varepsilon^2\rfloor\) with sufficiently small fixed \(c_2>0\), with probability at least \(1/2\) the controlled and noise displacements together stay below \(c_1R/2\). Applying the displacement estimate up to possible strip entry proves there is no strip entry (hence no termination) by \(m\) on this event. These estimates hold conditionally after any history beginning in the stated margin and are uniform against the opponent.

Combine Section 3 at radius \(R\) and Section 4 on radial success. Nonstopping of the gradient phase implies infinite duration, so (6) establishes the one-scale bound \(\Pr(\tau> \lfloor c_2R^2/\varepsilon^2\rfloor)\ge c_3(R+\alpha\varepsilon)^{-\beta}\) from each of the indicated starts (decrease \(c_2\) or round down one turn if necessary). Thus for every sufficiently large target radius there is a deterministic two-phase strategy with uniform conditional mean at least \(c_4 R^{2-\beta}/\varepsilon^2\). Crucially \(\beta<2\).

## 5. One deterministic strategy, not merely an unbounded strategic supremum

Preselect an increasing sequence \(R_n\) so that the two-phase bound from Section 4 at radius \(R_n\) is at least \(4^n\), for \(n=0,1,\dots\). Select \(n\) *within the observed play*, by different legal rules in the two models.

* In the noisy game, I initially prescribes \(v=0\) until the first observed \(v\ne0\). Because \(\mu_0=\delta_0\), the position is unchanged during all leading zero moves, and the first nonzero move can shift it by at most \(\alpha\varepsilon\). Let \(N\) count the leading zero moves. For each \(n\), \(\Pr(N\ge n)\ge2^{-n}\) by the event of \(n\) initial I wins. If no nonzero move ever occurs the game lasts forever, and otherwise the position at selection lies in the uniform start neighborhood for Section 3.
* In the noiseless fixed-length game, alternate opposite full-length moves on I's leading sequence of wins up to the first II win, which is observable. Let \(N\) be the number of the leading I wins. Now \(\Pr(N\ge n)=2^{-n}\). The net displacement before the first II win is at most \(\varepsilon\), and its additional shift is at most \(\varepsilon\). Hence this start too is in the designated neighborhood, no matter what II did.

After selection use the two-phase strategy with radius \(R_N\). The prescribed decisions are Borel functions of the allowed histories (the stack uses observed vector equality, and the radius/phase decisions are countable or continuous tests). No private randomization and no access to unobserved coins is needed. On \(N<\infty\), the conditional expected remaining duration is at least \(4^N\), against every future history-dependent strategy. If \(\Pr(N=\infty)>0\) the expectation is already infinite; otherwise \(\mathbb E4^N\ge4^n\Pr(N\ge n)\ge2^n\) for every \(n\), so it is infinite. This one strategy works independently of the opponent and proves the announced supercritical direction. The published subcritical results then identify (1) and (2) in their original critical-angle senses.

**Priority/scope.** The sharp angle for the classical *homogeneous PDE* at degree two and the general cancellation/gradient-calculation ideas are known and explicitly credited above. The novelty candidate is the discrete-game supercritical result through a strict, degree-below-two barrier, the subsequent time expenditure, and one legal deterministic strategy of infinite mean. Targeted searches for the DeBlassie–Smits conjecture, both original titles and the sharp critical angle located the authors' prior interval bounds and later PDE sector estimates, but no matching discrete threshold theorem. No claim is made about the exact critical endpoint, about the fixed max–min distance-strategy endpoint at \(\pi/3\), or about higher-dimensional cones.
