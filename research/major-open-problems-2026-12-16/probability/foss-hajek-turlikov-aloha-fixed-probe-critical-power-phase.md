# The fixed-probe ALOHA threshold: a second-order power phase diagram at equality

**Setting and scope.** Consider the fixed-probe class \(A_2(C,h,\beta)\) of [Foss–Hajek–Turlikov, 2016, §4, printed pp.158–159](https://hajek.ece.illinois.edu/Papers/FossTurlikovHajek15.pdf#page=9). Its strict load threshold for sublinear power steps is \(\lambda_\beta=z_\beta e^{-z_\beta}\), \(z_\beta=\log(1/\beta)/(1-\beta)>1\), in [the strict sublinear-power analysis](foss-hajek-turlikov-aloha-fixed-probe-sublinear-powers.md). Here we analyze **the equality load** \(\lambda=\lambda_\beta\), for iid integer arrivals with a finite exponential moment and for any admissible
\[
 h(s)=c s^\alpha+O(1),\qquad c>0,\quad 0<\alpha<1.
\]
This includes Bernoulli and Poisson input. It is the equality complement to the strict phase theorem, not a new count of the printed conjecture or a statement for every finite-mean law. No prior exact equality classification of these probes appeared in a targeted search. The zero-leading-coefficient surfaces below remain open.

Define, with \(b=\beta,\ z_*=z_\beta,\ \lambda_*=\lambda_\beta\),
\[
 G_*=\frac{2-(1+b)z_*}{(1-b)z_*}<0,\qquad
 K_\alpha=\frac{b z_*-(1-\alpha)(1+b-2/z_*)}{1-b}.
\]
The sign that determines the phase is the sign of
\[
 B_*=
 \begin{cases}
 c^{-1}C(1-\lambda_*)G_* ,&0<\alpha<1/2,\\
 c^{-1}C(1-\lambda_*)G_*+(c/2)\lambda_*K_{1/2},&\alpha=1/2,\\
 (c/2)\lambda_*K_\alpha,&1/2<\alpha<1 .
 \end{cases} \tag{1}
\]
If \(B_*<0\), the chain satisfies the compact-set positive recurrence criterion in Definition 1 of the source, from all starting states. For each set of stable parameters a grid-reset \(h\) with the displayed asymptotic also gives a unique aperiodic recurrent class and convergence in total variation from all states. If \(B_*>0\), every such \(h\) yields \(N_t+S_t\to\infty\) almost surely. In particular the equality load is stable throughout \(0<\alpha<1/2\), but can be unstable above it. For \(\alpha=1/2\) and \(K_{1/2}>0\), (1) changes sign at \(c^2=-2C(1-\lambda_*)G_*/(\lambda_*K_{1/2})\).

## 1. The cancellation and its second-order term

Write \(Q(n,p)=np(1-p)^{n-1}\) for the binomial success probability and \(j_\pm=Q(n,b/s)/2,Q(n,1/s)/2\) respectively, with \(j_s=j_++j_-\), \(d_s=j_+-j_-\). Then \(\Delta n=A-J\), and \(\Delta s=C,+h(s),-h(s)\) according to failure, smaller-probe success, and larger-probe success. For \(z=n/s\) in a fixed compact subset of \((0,\infty)\), uniformly as \(s\to\infty\),
\[
 \mathbb E\Delta n=a(z)+O(1/s),\qquad
 \mathbb E\Delta s=h(s)[d(z)+O(1/s)]+C[1-j(z)+O(1/s)],
\]
where
\[
 g(z)=ze^{-z},\quad j(z)=[g(bz)+g(z)]/2,\quad
 d(z)=[g(bz)-g(z)]/2,\quad a(z)=\lambda_*-j(z).
\]
These error estimates are obtained by expanding the binomial probabilities at fixed compact \(z\). Also \(\mathbb E(\Delta s)^2=c^2 s^{2\alpha}[j(z)+O(s^{-\alpha}+1/s)]\), and the abundance of the required arrival moments bounds \(\mathbb E|\Delta n|^r\) for every fixed \(r\).

At \(z=z_*\) both \(a,d\) vanish; \(d'(z_*)>0\) and \(a'(z_*)>0\). Set \(G_0=-a/d\) with its smooth value at \(z_*\). If \(\phi\) solves
\[
 (1-\alpha)\phi(z)-z\phi'(z)=G_0(z),
\]
then \(L=n+c^{-1}s^{1-\alpha}\phi(z)\) has \(\partial_s L=c^{-1}s^{-\alpha}G_0(z)\). This cancels the order-one drift exactly up to the displayed binomial and step-size errors. The second derivative in \(s\) is \(c^{-1}s^{-1-\alpha}[-\alpha G_0(z)-zG_0'(z)]\), so the estimator's squared jumps give the non-negligible term of order \(s^{\alpha-1}\). At \(z_*\), using \(b e^{-b z_*}=e^{-z_*}\),
\[
 G_0(z_*)=G_*,
 \qquad G_0'(z_*)=\frac{-b z_*+(1+b)-2/z_*}{(1-b)z_*},
 \qquad -\alpha G_* -z_*G_0'(z_*)=K_\alpha.
\]
For example the derivative follows from \((j''d'-j'd'')/[2(d')^2]\) at \(z_*\), where \(d''=(1-b)j'\). Strict convexity of \(u\mapsto1/u\) applied to \(z_*=\int_0^1(b+(1-b)t)^{-1}dt\) gives \((1+b)z_*>2\). This proves the signs and constants in (1).

## 2. Uniform Lyapunov construction

Write \(\varepsilon=\operatorname{sign}(B_*)\), \(\gamma=\min(\alpha,1-\alpha)\), and assume \(B_*\ne0\). We construct \(L\asymp n+s\) in the stable case and \(L\asymp 1+n\) in the escape case, adding a fixed constant and making a compact adjustment where needed. Start with an angular homogeneous function \(L_0=s\phi_0(z)\) which equals \(n\) on a small closed interval about \(z_*\). Prescribe \(H=(L_0)_s\) and integrate \(r'=-H/z^2,\ r=\phi_0/z\), starting at \(r=1\) on the flat interval; then \((L_0)_n=r-H/z\). Below the flat interval \(H\) has sign \(-\varepsilon\), above it sign \(\varepsilon\), except at a low-axis cutoff for escape. Thus \(\varepsilon H d\ge0\). On a fixed slightly wider neighborhood \(I\) of the flat interval use a sufficiently small positive multiple of the \(r_0\)-th power of distance to the flat interval for \(|H|\), with the indicated signs, where \(r_0\) is an integer larger than \(\max(3,1/(1-\alpha))\). This gives the exact vanishing order on both sides and \(|H'|\lesssim |H|^{1-1/r_0}\) there.

Here are explicit choices of the tails of \(H\). In the stable case take \(H=1\) for \(z\le\eta\), taper to a small positive \(h_0<1\) by \(2\eta\), and extend positively to the central prescription without exceeding \(h_0\) before that neighborhood. On \(z\le\eta\), \(L_0=s-D n\) for \(D\ge (1-h_0)/(2\eta)-1\); choose \(\eta\) sufficiently small that \(D\lambda_*>4C\) and \(j_s\le\lambda_*/4\) there. For the far high side, take a negative \(H\) ultimately equal to \(-D'\), with the additional negative magnitude introduced only above a large fixed \(Z\). The high-axis affine formula \(L_0=A'n-D's\) has \(A'/D'\) at most \(1/Z+o(1)\) as \(D'\to\infty\), by integrating \(r'\). Choose \(Z,D'\) so \(A'\lambda_*<D'C/2\). These choices keep \(r>0\) since \(r\ge1\) on both sides, and imply \(L_0\asymp n+s\) by checking its two positive axes and the compact normalized angles between them.

In the escape case use a uniformly small \(|H|\), set \(H=0\) on \(z\le\zeta_0\), negative on \((\zeta_0,\text{flat interval})\), and positive and eventually constant above the flat interval. Take \(0<2\zeta_0<\zeta_1<\lambda_*/2\) below \(I\), and a polynomial-order onset \(r_0\) just above \(\zeta_0\). Smallness of \(|H|\) ensures \(r\asymp1\) and \((L_0)_n\ge1/2\); \(L_0\) equals a constant times \(n\) on the low axis. On \(z\le\zeta_1\), the positive backlog drift is bounded below, and the adverse \(C(1-j_s)H\) term is made arbitrarily small by the same choice. Outside the specified tails and central neighborhoods take smooth transitions with the strict sign already prescribed.

On \(I\) now solve
\[
 (1-\alpha)\phi-z\phi'=G,\qquad G=- (L_0)_n a/d,\quad \phi(z_*)=0.
\]
The zero quotient extends smoothly and its coefficient at \(z_*\) agrees with §1, as \(L_0=n\) near \(z_*\). Set \(L=L_0+c^{-1}s^{1-\alpha}\phi(z)\) there; extend the correction with a smooth cutoff that vanishes outside a slightly wider compact angular interval, and cut it off at small \(s\). Its derivatives are bounded and it does not affect comparability or the affine tails. In the escape case choose the small-\(s\) cutoff high enough that the correcting \(n\)-derivative has absolute value \(<1/4\) everywhere.

The interval \(I\) may be taken sufficiently small that the strict leading sign in (1) is uniform there: first choose such a neighborhood for \(G_0\) and its solution from §1; then take the flat interval inside it and make \(H\) arbitrarily small in \(C^3\) there, so \(G,\phi\) are as close to these functions as needed. The additional first-order terms at scale \(s^{-\alpha}\) are \(c^{-1}\phi'a\) and \(c^{-1}G d(h(s)-c s^\alpha)\), with bounded step-size error. Both are uniformly small relative to the nonzero coefficient in (1) on shrinking \(I\), since \(a(z_*),d(z_*)=0\). The term \(c^{-1} C(1-j)G\) and the estimator quadratic coefficient \((c/2)j(-\alpha G-zG')\) are continuous and have the values in (1). Only the larger of the two scales is used unless \(\alpha=1/2\), when both are retained.

For clarity, the complete uniform estimates on \(I\), as \(s\to\infty\), are
\[
 \varepsilon\,\mathbb E\Delta L\ \ge c_1(|H|s^\alpha+s^{-\gamma}),
 \qquad \mathbb E(\Delta L)^2\ \le C_1(1+s^{2\alpha}H^2). \tag{2}
\]
Here and below Taylor calculations may restrict to arrivals at most \(s^\alpha\) on compact angle ranges; the exponential arrival tail and polynomial bounds make the discarded expectation smaller than every power of \(s^{-1}\). The angular step there is \(O(s^{\alpha-1})\), and the \(L_0\) Hessian is bounded by a constant times \(|H'|/s\). Its first-order Taylor error is therefore
\[
 O\big(s^{2\alpha-1}|H|^{1-1/r_0}+s^{2\alpha-1+(\alpha-1)(r_0-1)}\big)
 =o(|H|s^\alpha+s^{-\gamma}).
\]
For the first term split at \(|H|=s^{-\alpha-\gamma}\); both ratios are \(O(s^{\alpha-1+(\alpha+\gamma)/r_0})\). For the second use \(\alpha+\gamma\le1\). The correction has third derivatives \(O(s^{-2-\alpha})\); its third-order error is \(O(s^{2\alpha-2})=o(s^{-\gamma})\). Its mixed and \(n\)-quadratic terms are \(O(s^{-1})\), so only the estimator quadratic term remains. The term \(H h(s)d\) provides the favorable \(|H|s^\alpha\) part: wherever \(H\ne0\) on \(I\), \(z\) lies outside the flat interval and \(|d(z)|\) is bounded away from zero. Then \(O(|H|)\) directional errors are negligible. These facts prove the drift in (2). For the second-moment bound, during the estimator step the absolute \(H\) is \(O(|H(z)|+s^{-r_0(1-\alpha)})\), by the polynomial cutoff; the correction's \(s\)-derivative is \(O(s^{-\alpha})\). The \(n\)-derivative is bounded. Thus the step is bounded by \(C(1+A+s^\alpha|H|)\) in the same estimates.

On compact angle ranges outside \(I\) and away from the low escape cutoff, \(H\) is bounded strictly away from zero and its sign makes the \(h(s)d\) term dominate. The correcting drift there is bounded, and the base Taylor error \(O(s^{2\alpha-1})\) is \(o(s^\alpha)\). Hence the signed drift is at least a positive constant times \(s^\alpha\), with second moment \(O(1+s^{2\alpha})\). Near the low escape cutoff at \(\zeta_0\), apply the same polynomial estimate as in (2) with the favorable constant backlog drift in place of \(s^{-\gamma}\); on \(z\in[\zeta_0/2,\zeta_1]\) the signed drift is at least \(c(1+s^\alpha|H|)\) and the second moment is \(O(1+s^{2\alpha}H^2)\). Below \(\zeta_0/2\) the estimator cannot change the affine \(n\)-only expression for large state, and the bounded-gradient effect of arrivals crossing out of that region has an exponentially small tail at large \(n\). This gives positive constant drift and bounded second moment there, even with \(s\gg n\).

On the stable low affine tail and on either high affine tail the stronger pair of estimates is
\[
 \varepsilon\,\mathbb E\Delta L\ \ge c(1+h(s)j_s),
 \qquad \mathbb E(\Delta L)^2\le C_2(1+h(s)^2j_s). \tag{3}
\]
To see the extra favorable drift, \(|d_s|\ge c j_s\) with the indicated low or high sign. Indeed for \(s>1,n\ge1\) the ratio of the two successes is \(b((s-b)/(s-1))^{n-1}\); uniformly at small \(z\) and large \(s\) it is below one by a fixed factor, and at large \(z\) it is above one by a fixed factor in the sense \(j_+/j_-\ge 1+\delta_0\) (use \(\log((s-b)/(s-1))\ge(1-b)/s\)). At \(s=1\) on the far high tail the larger-probe success is zero. The constant part of the drift follows from the choices of the affine coefficients and \(j_s\to0\) uniformly at large \(z\) (use \(np(1-p)^{n-1}\le e(np)e^{-np}\)). The stable low tail uses \(a_{n,s}\ge3\lambda_*/4\). The affine formulas remain valid after the estimator step in sufficiently extreme angular ranges, since \(h(s)=o(s)\), and exponentially rare arrivals leaving the low range do not affect the inequalities. The fixed compact angular ranges between these extreme tails and the other checked ranges have strict nonzero \(H d\) and use the compact-angle estimate just above. This covers the entire quadrant at large state.

## 3. Positive recurrence or escape

In the stable case apply Taylor's formula to \(L^{1+\gamma}\) at large states. In (2) the main negative term is bounded above by \(-c[1+s^{\gamma+\alpha}|H|]\). The quadratic remainder is \(O(s^{\gamma-1}(1+s^{2\alpha}H^2))=o(1+s^{\gamma+\alpha}|H|)\). The other compact angles have a larger signed drift and the same comparison. In (3) the relative quadratic error is \(O((1+h^2j_s)/(L(1+hj_s)))=o(1)\), since \(h=o(s)\) and \(L\asymp n+s\). Large positive arrivals can be discarded in each Taylor estimate using their exponential tail, bounded derivatives of \(L\), and polynomial growth of the tested function. Thus the unbounded positive Lyapunov function has drift bounded above by a strictly negative constant outside a bounded rectangle. Stopping gives finite mean time to hit the rectangle, and finite mean return uniformly from inside, since the one-step value there has bounded expectation. This is precisely the source's recurrence criterion.

For a grid-reset \(h\), at \(1+kC\) set \(h=Ck\) for \(k=0,1,2\), then keep \(h=2C\) until a large grid index \(k_0\). For \(k\ge k_0\) use \(h=C[2+\lfloor (c/C)((1+kC)^\alpha-(1+k_0C)^\alpha)\rfloor]\), and interpolate linearly. The grid increments are 0 or \(C\) if \(k_0\) is large, hence this satisfies all monotonicity and divergence conditions and the stated asymptotic. The same return-path proof as in [the strict-load note](foss-hajek-turlikov-aloha-fixed-probe-threshold.md) applies: promote a positive backlog, use larger-probe successes with fresh fixed positive supported arrivals to reduce the estimator into the reset range, one failure if needed and then a larger-probe success to reset to 1, and smaller-probe successes with zero arrivals to drain it. Because \(\lambda_*<1\), both a positive count and zero are supported. Bounded rectangles give uniformly positive finite trials (each prescribed larger success has \(s\ge1+C\)); successive visits and the Lyapunov estimate give finite mean hitting time of \((0,1)\). Starting there, either one or two failures with the fixed positive count only on the last failure, then the reset success and zero-arrival drain, give return lengths differing by one. The anchored grid remains invariant, so its recurrent class is aperiodic and ordinary countable-chain convergence, plus the almost sure entrance from any original state, gives the total-variation assertion.

In the escape case \(L\asymp 1+n\), the same estimates with forward sign imply
\[
 \frac{\mathbb E(\Delta L)^2}{L\,\mathbb E\Delta L}\longrightarrow0
 \quad\text{uniformly as }L\to\infty.
\]
On the central angles use (2), where \(L\asymp s\) and \(\gamma<1\). At intermediate angles and the low cutoff use their corresponding estimates above, and at the high affine tail use (3) and \(s=O(n)\). On the low affine tail \(L\asymp1+n\) and the second moment is bounded. Negative jumps are uniformly \(o(L)\); this follows from \(h=o(s)\) for \(s=O(n)\), and for \(s\gg n\) the lower affine estimator step does nothing. The exponential arrival tail then gives
\(\mathbb E[(1+L_{\rm next})^{-1}-(1+L)^{-1}]<0\) at all sufficiently large \(L\), by Taylor expansion on moderate jumps; terms beyond a fixed small fraction of \(L\) have exponentially small effect. The stopped bounded inverse supermartingale gives an escape probability bounded away from zero from large enough \(L\), relative to any fixed bounded rectangle.

Finally, from any fixed bounded rectangle one can force the backlog above any given cutoff with uniformly positive probability in a fixed finite number of rounds. In each round prescribe a smaller-probe failure then a larger-probe success, with a fixed supported positive number of arrivals after each slot. The backlog increases by at least one per round, the larger success always uses \(s\ge1+C\), and the estimator stays bounded on these prescribed rounds since \(h(s)\ge C\) above some fixed height. Combining the trial with the inverse-supermartingale escape bound gives a uniformly positive chance of no further visits. The strong Markov property at visits separated by more than the trial length bounds their number geometrically. Hence every bounded rectangle is visited only finitely often almost surely. This completes the asserted nonzero-sign phase diagram.
