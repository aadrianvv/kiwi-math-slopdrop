# Brownian motion with constrained local time: full integral test and the square-root counterexample to entropic repulsion

Let \(X\) be standard one-dimensional Brownian motion started at zero with the Tanaka normalization of its local time \(L_t\) at zero. Let \(f:[0,\infty)\to(0,\infty)\) be finite, Borel, nondecreasing, with \(f(0)>0\), and suppose
\[
 b(s):=e^{-s/2}f(e^s)\longrightarrow c\in[0,\infty).
\]
In particular this covers the entire class in [Benjamini–Berestycki (2011), introduction and Conjectures 1–2, PDF pp.1–2](https://www.numdam.org/item/AIHPB_2011__47_2_539_0.pdf#page=2), which assumes \(f(t)/\sqrt t\) nonincreasing, and also allows nonmonotone convergence of the ratio to \(c\). Write \(P_T=P(\,\cdot\mid L_u\le f(u)\text{ for all }u\le T)\).

1. The laws \(P_T\) converge to a unique law \(Q\), in total variation on every fixed finite path window. The local time exists under \(Q\) with its usual pathwise meaning. The limit is transient, \(|X_t|\to\infty\) a.s., if and only if
\[
 I(f)=\int_1^\infty f(t)t^{-3/2}\,dt<\infty.
\]
If \(I(f)=\infty\), it is recurrent in the authors' literal stronger sense: \(\limsup X_t=+\infty\), \(\liminf X_t=-\infty\) almost surely.
2. If \(c=0\) and \(f(t)\to\infty\), then \(L_t/f(t)\to0\) in \(Q\)-probability, so the qualitative entropic-repulsion assertion in their Conjecture 2 holds in that regime. If \(c>0\), it is false: in fact
\[
 \frac{L_t}{\sqrt t}\ \Longrightarrow\ M_c:=\sup_{v\ge0}e^{-v/2}Z^*_{-v},
\]
where \(Z^*\) is the stationary two-sided ground-state transform of the Ornstein–Uhlenbeck process killed at \(c\). Almost surely \(M_c>0\), with essential infimum \(0\) and essential supremum \(c\). Thus \(f(t)=c\sqrt{1+t}\), for example, verifies all assumptions of the original conjecture and refutes it. The conjecture's more specific subcritical fixed-logarithmic-deficit estimate is not asserted here.

Benjamini–Berestycki already prove tightness and the convergent-integral implication. Their Conjecture 1 explicitly singles out \(f(t)\sim\sqrt t\) as open in that paper. [Kolb–Savov (2016), §2.2 and Theorems 3–4](https://arxiv.org/pdf/1312.4131#page=9) prove recurrence and a repulsion envelope with \(f/\sqrt t\to0\) and additional logarithmic smallness (not their critical square-root example). [Barker, Assumptions 3.1, 3.5 and Propositions 3.10, 3.15](https://arxiv.org/pdf/1806.05965#page=4) extends the integral criterion to more general inverse local times, but imposes rate and regularity restrictions: in the stable Brownian case (3.1) requires \(t\,\overline\Pi(g(t)/(\log t)^\beta)\to0\) for \(\beta>8/5\) and other hypotheses, and (3.3) has power smallness. Those results are credited in their scope. The square-root-boundary Ornstein–Uhlenbeck reduction and ground-state conditioning are classical (see, e.g., [Oçafrain (2020), two-sided renormalized Brownian motion, §3.1](https://www.esaim-ps.org/articles/ps/pdf/2020/01/ps190069.pdf)); our new use is the full moving-wall local-time limit, sharp recurrence across the original range, and actual local-time law/counterexample at the critical scale.

## 1. The exact scalar wall and its spectral limit

By Tanaka and Skorokhod reflection, with a standard Brownian motion \(B\) coupled to \(X\),
\[
 |X_t|=S_t-B_t,\qquad L_t=S_t,\qquad S_t=\max_{u\le t}B_u.
\]
For instance \(B=-\int\operatorname{sgn}(X_u)\,dX_u\). Since \(f\) is nondecreasing, the conditioning is exactly \(E_T=\{B_u\le f(u)\text{ for all }u\le T\}\). It has positive probability for every finite \(T\), by \(f(0)>0\) and the constant-wall reflection formula. The process \(Z_s=e^{-s/2}B_{e^s}\), for \(s\ge0\), is stationary under the unconditioned law, with invariant standard normal measure \(\pi\) and generator \(\tfrac12\partial_{xx}-\tfrac12x\partial_x\). The event before physical time 1 stays in the initial past; in logarithmic time the subsequent wall is \(b(s)\). A monotone \(f\) may jump: the all-time condition is measurable by dense times and continuity of \(B\), using rational times approaching each point from below. No regularity of wall derivatives is needed.

Work on \(H=L^2(\pi)\). Let \(K_n\) be the one-unit OU transition from \(n\) to \(n+1\) retaining only paths with \(Z_s\le b(s)\), including endpoints. Let \(K\) be the same unit transition for the fixed wall \(c\), extended by zero for states at or above \(c\). Each kernel is dominated by the unconditioned Mehler kernel \(p_1(x,y)\), square-integrable against \(\pi\otimes\pi\), even after multiplication by any polynomial in \(x,y\). Indeed the square times the two normal densities is an integrable Gaussian: for OU correlation \(r=e^{-1/2}\), the two quadratic coefficients in the diagonal coordinates are \((1-r)/(2(1+r))\) and \((1+r)/(2(1-r))\). Uniform convergence \(b\to c\) brackets \(K_n\) between the constant-wall kernels at \(c-\epsilon\) and \(c+\epsilon\). For fixed endpoints except a null set the maximum of the OU bridge has no atom at \(c\): on finite intervals its law is absolutely continuous with respect to Brownian bridge (equivalently, localize the drift Girsanov density and then disintegrate at the endpoint); for the latter the reflection formula applies. Thus dominated convergence gives \(\delta_n=\|K_n-K\|_{2\to2}\to0\), in fact Hilbert–Schmidt convergence. The same holds for adjoints.

The fixed kernel is compact, self-adjoint, nonnegative as an operator by the half-unit semigroup square, and strictly positive on \((-\infty,c)^2\) by bridge support. Hence it has a simple positive largest eigenvalue \(\lambda\) with normalized eigenfunction \(h\ge0\), positive inside and zero outside, and
\[
 Kh=\lambda h,\quad \|h\|_2=1,\quad \|K|_{h^\perp}\|=\lambda_2<\lambda .
\]
This follows directly from the compact spectral theorem: replacing a sign-changing top vector by its modulus strictly increases its quadratic form, and positivity of the kernel forces the resulting eigenfunction positive and excludes an orthogonal second top vector. The fixed-wall ground-state transform has transition \(e^{\alpha t}K_c^{(t)}(x,dy)h(y)/h(x)\), with \(\alpha=-\log\lambda\); the semigroup shares the simple top eigenspace, and its invariant law is \(h^2\pi\). It is stationary reversible in this law and ergodic by the spectral gap. On a fixed negative compact interval the eigenfunction is uniformly bounded below (using its kernel representation and a uniformly positive killed bridge probability between negative compact intervals).

Here is the needed normalization estimate. For \(D_n=K_n\) or \(K_n^*\), on the ball
\( \langle g,h\rangle=1,\ \|g-h\|_2\le R\) set
\(\mathcal N_n(g)=D_n g/\langle D_n g,h\rangle\).
For each fixed \(R\) and all sufficiently late \(n\), it maps this ball into itself and contracts by one common \(\kappa<1\). To verify it, write \(g=h+w\), \(w\perp h\), \(D_n=K+F_n\), \(\|F_n\|\le\delta_n\). Its perpendicular coordinate is
\[
 \frac{Kw+\operatorname{proj}_{h^\perp}F_n(h+w)}
 {\lambda+\langle F_n(h+w),h\rangle}.
\]
The denominator is \(\lambda+O_R(\delta_n)\) and bounded below; subtraction for two \(w\)'s gives Lipschitz constant \(\lambda_2/\lambda+O_R(\delta_n)\), and the image of zero has norm \(O(\delta_n)\). This proves contraction and invariance. In particular the same constants can be used with any previously specified larger finite radius after moving the starting index later.

## 2. Existence, forward normalization, and late log-time stationarity

For log horizon \(A\), the backwards survival function at integer \(n\le\lfloor A\rfloor\) is the product \(K_n\cdots K_{\lfloor A\rfloor-1}\) applied to the survival function for the last fractional block. Normalize by its \(h\)-inner product. The fractional terminal function is in \([0,1]\), and its \(h\)-inner product is bounded below uniformly for late horizons, since on a fixed negative interval it can stay below 0 throughout a whole unit block with uniformly positive probability. This includes an integer terminal horizon (with its endpoint constraint). Start with a radius containing all these normalized vectors. The preceding contraction shows that at each sufficiently late fixed \(n\) normalized functions from any two horizons beyond an integer \(m\) differ by at most \(2R\kappa^{m-n}\). Their \(H\)-limits \(v_n\) are nonnegative and \(h\)-normalized, are compatible by \(v_n=\mathcal N_n(v_{n+1})\) with \(D_n=K_n\), and satisfy
\[
 \|v_n-h\|_2\le C\sum_{j\ge n}\kappa^{j-n}\delta_j\longrightarrow0 .
\tag{1}
\]
The Brownian past through physical time \(e^n\) under \(E_T\) has density proportional to its past survival indicator times that normalized future vector evaluated at \(Z_n\). The unconditioned \(Z_n\)-law is \(\pi\), so the densities converge in \(L^1\), even before normalizing. The limiting normalizer is positive for sufficiently late \(n\): \(v_n\) is positive on a positive-measure subset of a fixed negative interval by (1), and the past survival endpoint density is strictly positive there since staying below the constant \(f(0)\) already has positive density by reflection. These consistent marginal limits give a continuous-path law, with total variation convergence on each finite physical window. The same argument applies jointly to \((X,B,L)\), since on that original past \(L\) and \(B\) are defined before conditioning and the density depends only on \(B\). Thus the identities and usual occupation-density local-time version continue to hold by finite-window absolute continuity. Equivalently one may take the limiting \(B\), reflect it, and attach independent fair signs to the excursions of \(S-B\): the original Brownian excursion signs are independent of \(|X|\), hence of \(B=S-|X|\), and conditioning on \(B\) alone leaves the sign kernel unchanged. This also establishes the infinite conditional sign law by consistency.

We next control the forwards endpoint density; it cannot be assumed to enter a contraction ball without an estimate. Let \(\nu_n\) be the original law of \(Z_n\) given just \(E_{e^n}\). The corresponding law under the smaller constant wall \(f(0)\) is stochastically below it, and the unconditioned \(\pi\) is stochastically above it. For completeness, a finite vector of Brownian times has Gaussian density with nonnegative adjacent cross terms in its log-density and zero other cross terms. It satisfies the lattice inequality of the FKG theorem. Coordinatewise upper truncation preserves it; in the larger truncated law, further upper truncation is a decreasing event and reduces the expectation of each increasing function. An increasing sequence of finite time grids and continuity gives the stated orders under the all-time conditioning. By reflection, the lower comparison's normalized endpoint density at \(t=e^n\), with \(z=B_t/\sqrt t\) and \(u=f(0)/\sqrt t\), is
\[
 \mathbf1_{\{z\le u\}}\frac{\phi(z)-\phi(2u-z)}{2\Phi(u)-1}.
\]
For \(t\ge1\) and \(z<0\) it is at most \(C(1+|z|)\phi(z)\), by \(1-e^{-2u(u-z)}\le2u(u-z)\) and \(2\Phi(u)-1\ge C^{-1}u\). Consequently \(\nu_n\) has a uniform Gaussian bound on both tail probabilities and \(\nu_n((-\infty,-1])\ge\pi((-\infty,-1])>0\).

For an integer length \(d\) large but fixed, survival on the next \(d\) units given \(\nu_n\) is uniformly bounded below: use its mass at \(x\le-1\) and staying below 0 during \(d\). Its unnormalized terminal density is bounded by \(\int p_d(x,\cdot)\nu_n(dx)\). The Mehler norm satisfies
\(\|p_d(x,\cdot)\|_2^2=p_{2d}(x,x)=C_d\exp(e^{-d}x^2/(1+e^{-d}))\).
Minkowski and the Gaussian tails give a uniform \(L^2\) bound for the normalized density of \(\nu_{n+d}\). Also \(\nu_n\) places uniformly positive mass in some fixed compact interval \([-R_0,-1]\); as \(h\) has a positive minimum there, its \(h\)-overlap is uniformly bounded below. Thus the \(h\)-normalized past endpoint densities \(g_n\) are uniformly bounded in \(H\). For sufficiently late \(n\) they lie in one invariant contraction ball for \(D_n=K_n^*\) and satisfy \(g_{n+1}=\mathcal N_n(g_n)\). The bound \(\|g_{n+1}-h\|_2\le\kappa\|g_n-h\|_2+C\delta_n\) now gives \(g_n\to h\).

On any fixed integer-length late logarithmic window \([n,n+m]\), the \(Q\)-law relative to stationary free OU path law has density proportional to past weight \(g_n(Z_n)\), the moving survival indicator on the window, and future weight \(v_{n+m}(Z_{n+m})\). Both weights converge in \(L^2(\pi)\) to \(h\); Cauchy–Schwarz on the stationary OU path gives convergence of their products in \(L^1\). The moving indicator converges in probability to the constant-wall one by the atomless maximum, and the limiting weighted normalizer is \(\lambda^m>0\). So on every fixed late log-time window there is total variation convergence to the stationary ground-state process \(Z^*\). Real starting times follow by embedding in an integer-start window of a fixed larger integer length and restricting, using stationarity of the limit.

## 3. A sharp crossing count and the full signed recurrence criterion

Put \(a_n=\inf_{s\in[n,n+1]}b(s)\), \(\bar a_n=\sup_{s\in[n,n+1]}b(s)\). Nondecreasing \(f\) gives
\[
 a_n\ge e^{-1/2}b(n),\qquad \bar a_n\le e^{1/2}b(n+1),\qquad
 I(f)=\int_0^\infty b(s)\,ds.
\]
In particular divergence forces \(\sum a_n=\infty\), and convergence forces \(\sum\bar a_n<\infty\) (use the same lower bound on the next block to bound \(b(n+1)\) by its integral).

Fix a nondegenerate closed interval \(J\subset(-\infty,-1)\). In block \([n,n+1]\) mark paths with endpoints in \(J\), staying below the constant \(a_n\), and reaching \(a_n/2\). This event \(F_n\) is part of survival for the actual wall. Let \(A_n\) be its (unnormalized) killed transition kernel. Uniformly for \(x,y\in J\) and all late \(n\),
\[
 C^{-1}a_n\le A_n(x,y)\le C a_n
 \quad\text{(density relative to \(\pi\))},\qquad
 A_n(x,y)=0\text{ off }J^2.
\tag{2}
\]
To prove it use \(Z_u=e^{-u/2}(x+\widetilde B_{e^u-1})\) on the unit block. Given \(Z_1=y\), the Brownian path in parentheses is a bridge from \(x\) to \(\sqrt e\,y\) of duration \(e-1\). A bridge maximum in \((\sqrt e\,a_n/2,a_n)\) ensures the mark, since \(\sqrt e/2<1\). A mark requires the maximum in \([a_n/2,\sqrt e\,a_n]\). For endpoints in these fixed negative compacts and barriers in a fixed bounded nonnegative interval, the derivative of the bridge maximum CDF
\(1-\exp(-2(m-x)(m-\sqrt e\,y)/(e-1))\)
is bounded above and below by positive constants. Multiply by the positive continuous Mehler density on \(J^2\). This proves (2) even if \(a_n\to0\). In particular \(\|A_n\|_{2\to2}\le C a_n\).

The probability of this mark under \(Q\) is
\[
 Q(F_n)=\frac{\langle g_n,A_n v_{n+1}\rangle}
 {\langle g_n,K_n v_{n+1}\rangle}\asymp a_n .
\]
Here \(g_n,v_{n+1}\to h\), both integrals of these weights on \(J\) tend to the positive integral of \(h\), and the denominator tends to \(\lambda\). Moreover for any bounded \(h\)-normalized forward vector \(g\) in the same type of ball, the functional
\(g\mapsto\langle g,A_n v_{n+1}\rangle/\langle g,K_n v_{n+1}\rangle\)
has Lipschitz constant \(C a_n\), since the denominator is uniformly bounded below at late \(n\) by \(K_nv_{n+1}\to\lambda h\). After marking an earlier block \(m\), its unnormalized forwards vector at \(m+1\) is \(A_m^*g_m\), prior to future survival weighting. Its \(h\)-normalized version has uniformly bounded norm by (2) and positivity on \(J\); numerator norm is \(O(a_m)\) and the \(h\)-overlap is bounded below by a constant times \(a_m\). Choose a ball containing both such vectors and the unmarked ones, and take the start index late enough for contraction. Propagating by normalized \(K_j^*\) to \(n>m\) then bounds the difference in forwards vectors by \(C\kappa^{n-m-1}\). This is the correct prior vector for computing \(Q(F_n\mid F_m)\); the future factor is inserted only in the displayed probability ratio, not twice. Thus
\[
 |\operatorname{Cov}_Q(\mathbf1_{F_m},\mathbf1_{F_n})|
 \le C a_m a_n\kappa^{n-m-1}.
\tag{3}
\]
Since \(a_n\) are bounded, count variance is \(O(\sum a_n)\). If \(\sum a_n=\infty\), its mean diverges and Chebyshev on a subsequence along which the mean exceeds \(2^j\), followed by Borel–Cantelli, gives infinitely many marked blocks almost surely.

In that case \(f(t)\to\infty\) (a bounded \(f\) gives finite \(I\)). A mark reaches a physical \(B\)-height at least \(e^{n/2}a_n/2\ge e^{-1/2}f(e^n)/2\), so \(B\) attains records at arbitrarily late times, and \(S-B\) has zeros arbitrarily late. Also \(B\) takes arbitrarily large negative values at arbitrarily late times under \(Q\): the same Gaussian monotonicity shows that every finite-window decreasing event for \(B\) has at least its ordinary Brownian probability under \(P_T\), then under \(Q\) by local TV convergence. Apply this to going below \(-M\) on a growing window after a deterministic time, then use all integers \(M\) and starting times. Hence \(S-B\) has arbitrarily large excursion heights. Each excursion is finite since zeros occur arbitrarily late, so unbounded heights can be selected from distinct excursions. Independent fair signs make \(X\) unbounded both above and below almost surely, the original recurrence convention.

For the converse and repulsion, the following uniform upper bound is useful. In a late block, keep survival under its true wall and mark the event \(\sup Z\ge -\epsilon\), \(0\le\epsilon\le1\). Its kernel has operator norm at most \(C(\bar a_n+\epsilon)\). Indeed the Brownian bridge maximum in the same time change is between \(-\sqrt e\,\epsilon\) and \(\sqrt e\,\bar a_n\). Reflection bounds this band's probability by \(C(\bar a_n+\epsilon)(1+|x|+|y|)\), also when either endpoint lies in the band: the CDF is zero until the larger endpoint and continuous there, and its right derivative obeys that polynomial bound. The polynomially weighted Mehler kernel is Hilbert–Schmidt as checked in §1. Thus the \(Q\)-probability is at most \(C(\bar a_n+\epsilon)\) by the bounded forward and backward vectors and positive normalizer. If \(\sum\bar a_n<\infty\), take \(\epsilon=M e^{-n/2}\) at all sufficiently late indices. Borel–Cantelli gives \(B_t<-M\) eventually, for each integer \(M>0\). This implies \(|X_t|=S_t-B_t\to\infty\), completing the full integral test.

## 4. Repulsion below, and its failure at, the square-root scale

If \(c=0\) and \(f\to\infty\), fix \(0<\varepsilon<1\). Let \(u_t\) be the first time when \(f\) exceeds \(\varepsilon f(t)\) (take the infimum, which may occur at a jump). Then \(u_t\to\infty\), \(S_{u_t}\le f(u_t-)\le\varepsilon f(t)\) by continuity, and \(f(t)/\sqrt{u_t}\to0\): if \(u_t<t\), use times tending down to \(u_t\) with \(f\ge\varepsilon f(t)\) and \(f(v)/\sqrt v\to0\); if \(u_t=t\), this is the assumption. Thus a record \(S_t>\varepsilon f(t)\) requires a positive \(Z\) on \([\log u_t,\log t]\). By the upper mark bound with \(\epsilon=0\) its probability is at most \(C\sum \bar a_n\) over the intersected blocks. On all but the last block use \(\bar a_n\le e^{-n/2} f(t)\) and a geometric sum, giving \(C f(t)/\sqrt{u_t}=o(1)\). The last block contributes \(o(1)\) because \(b\to0\). This proves \(L_t/f(t)\to0\), and a deterministic sufficiently slowly increasing \(\omega\) gives the qualitative envelope.

Finally, for \(c>0\), set \(t=e^s\). The record identity gives \(S_t/\sqrt t=\sup_{u\ge0}e^{-u/2} Z_{s-u}\), with \(Z_r=e^{-r/2}B_{e^r}\) also for negative \(r\) and with the value 0 allowed at time 0. Truncating \(u\le H\) and allowing 0 changes the value by at most \(e^{-H/2}b(s-H)\), since all earlier records obey the actual wall. For fixed \(H\) apply the late-window stationary limit from §2, then send \(H\to\infty\). The claimed law \(M_c\) follows. The stationary ground-state process visits a fixed positive interval inside \((0,c)\) infinitely often in its past, by ergodicity, so \(M_c>0\) a.s. Its essential supremum is \(c\), already forced by the marginal of \(Z^*_0\) having support up to \(c\). Its essential infimum is 0: choose large \(H\) with \(c e^{-H/2}<\varepsilon\), and use positive probability that the stationary path stays negative throughout \([-H,0]\), by the positive initial density on a negative compact and the strictly positive probability of a negative OU tube under the ground-state transform. Since \(f(t)/\sqrt t\to c\), the ratio \(L_t/f(t)\) therefore cannot tend to zero in probability for any \(c>0\); in fact for every deterministic \(\omega(t)\to\infty\), \(Q(L_t\le f(t)/\omega(t))\to0\).