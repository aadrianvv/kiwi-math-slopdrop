# The Brownian-sheet ratio ergodic theorem is false for unweighted integrable observables
Research manuscript. This answers **Khoshnevisan’s Open Problem 7** in the [30 June 2001 Swiss Probability Seminar slides, PDF p. 15, after Theorem 7](https://www.math.utah.edu/~davar/transparencies/SPS.pdf#page=15). The question is whether the weighted hypothesis \(f,g\in L^1((1+|x|)\,dx)\) can be replaced by \(f,g\in L^1(dx)\) in the almost-sure **uniform** ratio ergodic theorem over the Brownian lines \(W(s,\cdot)\), \(1\le s\le2\). The later [Khoshnevisan–Révész–Shi Ann. IHP 40 (2004), §4.2, Theorem 4.3, p. 17](https://www.numdam.org/article/AIHPB_2004__40_1_1_0.pdf#page=17) states the weighted result with denominator \(L_T^0(W(s,\cdot))\); its ratio form follows by applying it to both functions. [Their §5(3), printed p. 23](https://www.numdam.org/article/AIHPB_2004__40_1_1_0.pdf#page=23) asks the printed \(L^2(dx)\) version; the counterexample below lies in both \(L^1\) and \(L^2\). Targeted searches on the exact uniform theorem and the unweighted relaxation located the preprint and journal paper but no prior counterexample. Classical fixed-line ergodicity is not contradicted. The apparent prior claim of simultaneous fixed-line convergence in slide PDF p. 14 and journal §5(3) is addressed explicitly in §4 below.

**Theorem.** There are deterministic nonnegative \(f,g\in C^\infty(\mathbb R)\cap L^1(\mathbb R)\), bounded with all derivatives bounded, with \(g(0)>0\), \(\int g=1\), and \(g\in L^1((1+|x|)\,dx)\), and deterministic \(T_n\uparrow\infty\), such that, almost surely,
\[
 \left\{s\in[1,2]:\ \limsup_{n\to\infty}
 \frac{\int_0^{T_n} f(W(s,t))\,dt}{\int_0^{T_n} g(W(s,t))\,dt}
 =+\infty\right\}
\]
is a dense \(G_\delta\) of Lebesgue measure zero. In particular the uniform limsup is infinite, even on every nondegenerate subinterval. One can choose \(g\) compactly supported or strictly positive everywhere (for example a Gaussian), and these same \(f,g,T_n\) work for the standardized lines \(W(s,\cdot)/\sqrt{s}\). The same result holds on \([1,2]^k\) for the corresponding \((k+1)\)-parameter standard sheet, with \(f,g,T_n\) allowed to depend on \(k\).

## 1. A spatially abundant low-at-zero, high-at-one event
Let \(Y(\mathbf s,t)\) be a standard \((k+1)\)-parameter sheet, \(\mathbf s\in[1,2]^k\), and \(U^{\mathbf s}=Y(\mathbf s,\cdot)/\sqrt{v(\mathbf s)}\), where \(v(\mathbf s)=\prod_i s_i\). All local times here are occupation densities with respect to elapsed \(dt\), so
\[
 L_t^x(Y(\mathbf s,\cdot))=v(\mathbf s)^{-1/2}
 L_t^{x/\sqrt{v(\mathbf s)}}(U^{\mathbf s}).
\]
Put \(t_0=\epsilon^2\), \(r=\log(1/\epsilon)\). There is \(b=b_k>0\) such that the event \(F_{\mathbf s}\) below has probability between \(c_k\epsilon\) and \(C_k\epsilon\), uniformly in \(\mathbf s\) and all small \(\epsilon>0\):
\[
 L_{t_0}^0(U^{\mathbf s})\le\epsilon/4,\qquad
 U^{\mathbf s}_{t_0}\in[\epsilon,2\epsilon],\qquad
 \inf_{t_0\le t\le1}U_t^{\mathbf s}>0,\qquad
 L_1^1(Y(\mathbf s,\cdot))\ge b.                       \tag{1}
\]
The early conditions have fixed positive probability by Brownian scaling and the positive joint density of Brownian value and local time at time 1. For the later conditions put \(a=v(\mathbf s)^{-1/2}\in[2^{-k/2},1]\), choose fixed \(d\in(0,2^{-k/2}/4)\), and let \(U\) run killed at zero up to time \(1/2\). Its reflected density from \(x\in[\epsilon,2\epsilon]\), at \(y\in[a+d,a+2d]\), is at least \(c_k x\): the exact density at time \(h=1/2-t_0\) is
\[
 \frac{2}{\sqrt{2\pi h}}e^{-(x^2+y^2)/(2h)}\sinh(xy/h).
\]
From that interval it hits \(a\) before time \(3/4\) with probability bounded below by the reflection principle, without having reached zero. At that hitting time use a fixed short duration \(\eta<1/8\) during which a centered Brownian motion has local time at zero at least \(\sqrt\eta\) and absolute maximum less than \(d\), with positive probability. Indeed choose \(M<\infty\) so that \(\{L_1^0\ge1,\sup_{t\le1}|U_t|<M\}\) has positive probability and then use \(M\sqrt\eta<d\). Thereafter, from a position at least \(a-d>0\), remaining strictly positive through time 1 has probability bounded below. The strong Markov property gives the uniform lower bound in (1), with \(b=2^{-k/2}\sqrt\eta\). For the standardized field \(Y/\sqrt v\) the same proof is used with \(a=1\) and the very same \(b\) (its line variances are 1). The uniform upper bound follows from the one-dimensional survival upper bound \(C x\) from \(x\in[\epsilon,2\epsilon]\) at \(t_0\).

For completeness the two-line bound, also used in the companion on the minimum line local time, is
\[
 \Pr(F_{\mathbf s}\cap F_{\mathbf s'})
 \le C_k\epsilon\exp[-c_k r\|\mathbf s-\mathbf s'\|_\infty^{1/2}]
 \qquad(\mathbf s\ne\mathbf s').                       \tag{2}
\]
Drop all but the two positivity requirements after \(t_0\). The standard noises have correlation \(\rho=\prod_i\sqrt{\min(s_i,s_i')/\max(s_i,s_i')}\). Whitening maps the positive quadrant to a wedge of opening \(\gamma=\arccos(-\rho)\), and the starting vector at \(t_0\) becomes unconditionally \(N(0,t_0I_2)\). The future standard planar Brownian motion is independent of it. Survival for a duration \(1-t_0\) from radius \(a_0\) is at most \(C a_0^{\pi/\gamma}\), uniformly in \(\gamma\in[\pi/2,\pi)\) and \(\epsilon<1/2\). One can see uniformity directly from the [Bañuelos–Smits cone heat kernel, Lemma 1 and (2.2)](https://link.springer.com/content/pdf/10.1007/s004400050111.pdf#page=4): after rescaling to duration 1 the sine eigenfunctions have uniformly bounded norms and the absolute radial integral for mode \(\nu=j\pi/\gamma\) is bounded by a constant times \(\int_0^\infty u e^{-(a_0^2+u^2)/2}I_\nu(a_0u)\,du\). For \(a_0\le1/2\), the Bessel series bounds this by \(C a_0^\nu\Gamma(1+\nu/2)/\Gamma(1+\nu)\le C' a_0^\nu\), and summation gives the radius bound. Larger \(a_0\) use the trivial bound 1. Integrate \(a_0^{\pi/\gamma}\) against the whitened starting vector and use \(\pi/\gamma-1\ge c\sqrt{1-\rho}\) and \(1-\rho\ge c_k\|\mathbf s-\mathbf s'\|_\infty\).

Take the full deterministic grid \(G(\epsilon)\subset[1,2]^k\) of step \(r^{-2}\) in each coordinate, starting at 1. For every fixed nonempty relatively open box \(J\subset[1,2]^k\) the count of \(F_{\mathbf s}\) on \(G(\epsilon)\cap J\) has mean at least \(c N_J\epsilon\) and second moment at most \(C N_J\epsilon\), where \(N_J=\#(G(\epsilon)\cap J)\asymp_J r^{2k}\) as \(\epsilon\downarrow0\). In fact after fixing one grid point the pair bounds sum to at most \(C\epsilon\sum_{\mathbf j\in\mathbb Z^k\setminus\{0\}}\exp[-c\|\mathbf j\|_\infty^{1/2}]\). Hence
\[
 \Pr\{\exists \mathbf s\in G(\epsilon)\cap J:F_{\mathbf s}\}
 \ \ge c_J\epsilon(\log(1/\epsilon))^{2k}.                 \tag{3}
\]

## 2. Sending disjoint time blocks to sparse spatial bumps
For \(n\ge16\) put \(a_n=1/[n(\log n)^2]\), \(\lambda_n=\log\log n\), and \(\epsilon_n=a_n/\lambda_n\), and let \(G_n=G(\epsilon_n)\). Then \(\sum_n a_n<\infty\), \(\lambda_n\to\infty\), and \(\sum_n\epsilon_n(\log(1/\epsilon_n))^{2k}=\infty\) for every \(k\ge1\). Choose \(g\ge0\) smooth of integral 1, positive near zero, bounded with all derivatives bounded and in \(L^1((1+|x|)\,dx)\); it can be compactly supported or Gaussian. Choose a nonnegative smooth \(\varphi\) of integral 1 supported in \((0,1)\). We will take \(f=\sum_{n\ge16}a_n\varphi(\,\cdot-x_n)\) for increasing deterministic \(x_n\) with disjoint supports.

For a standard sheet \(Y\), at the finitely many lines \(\mathbf s\in G_n\) the occupation densities at time 1 for both the raw and standardized fields are continuous as functions of \(x\) and compactly supported. Choose deterministic \(\delta_n>0\), \(M_n<\infty\) so that, with probability at least \(1-2^{-n}\), simultaneously for both fields at those lines their oscillation relative to the value at zero is at most \(\epsilon_n/4\) for \(|x|\le2\delta_n\), their oscillation relative to the value at one is at most \(b/2\) for \(|x-1|\le2\delta_n\), and their maximum over all levels is at most \(M_n\). Choose \(R_n\ge1\) with \(\int_{|y|>R_n} g(y)\,dy\le\epsilon_n/(4M_n)\). The laws used for these choices do not depend on \(x_n\). Set \(T_{15}=0\). Recursively choose \(x_n\) sufficiently large that \(x_n>x_{n-1}+2\) (where applicable), \(R_n/x_n\le\delta_n\), and
\[
 \|g\|_\infty T_{n-1}\le \epsilon_n x_n/4,\qquad
 \Pr\left\{\max_{\mathbf s\in G_n}|W(\mathbf s,T_{n-1})|>
          \delta_n x_n\right\}\le2^{-n}.
\]
The latter is possible because it concerns a finite family at a previously fixed time. Set \(T_n=T_{n-1}+x_n^2\). The separate sheets
\[
 Y_n(\mathbf s,u)=x_n^{-1}\big[W(\mathbf s,T_{n-1}+x_n^2u)
                            -W(\mathbf s,T_{n-1})\big],\qquad 0\le u\le1,
\]
are independent standard sheets on their normalized last-time interval; this follows from the covariance and the disjoint deterministic time increments. The two failure probabilities bounded by \(2^{-n}\) and the first Borel–Cantelli lemma give, for all large \(n\), the displayed control of inherited positions and the local-time controls for \(Y_n\) simultaneously. The same initial-position bound holds for the standardized field, whose values are divided by \(\sqrt{v(\mathbf s)}\ge1\).

On such a block, if a grid line satisfies (1) for \(Y_n\), let \(w=W(\mathbf s,T_{n-1})\). Its occupation density over that block, at physical level \(y\), is \(x_n L_1^{(y-w)/x_n}(Y_n(\mathbf s,\cdot))\). For \(|y|\le R_n\) the normalized level is within \(2\delta_n\) of zero and this density is at most \(x_n\epsilon_n/2\) by (1) and the zero oscillation bound. Outside that physical interval the contribution of the tail of \(g\) is at most \(x_n M_n\int_{|y|>R_n} g\le x_n\epsilon_n/4\). For \(y\in[x_n,x_n+1]\) the normalized level is within \(2\delta_n\) of one and the density is at least \(x_n b/2\). The identical comparison works on the standardized line using its own inherited start and normalized occupation density. Nonnegativity of all the bumps, the integrals of \(g,\varphi\), and the deterministic past bound therefore give
\[
 \int_0^{T_n}g(W(\mathbf s,t))\,dt\le x_n\epsilon_n,\qquad
 \int_0^{T_n}f(W(\mathbf s,t))\,dt\ge x_n a_n b/2.          \tag{4}
\]
In particular the ratio is at least \((b/2)\lambda_n\). The resulting \(f\) and all its derivatives are bounded by disjointness and the fixed bump; it is integrable by summability of the \(a_n\).

## 3. Fixed lines, exceptional lines, and the published normalization
For each fixed open box in a countable base the events in (3) for the independent sheets \(Y_n\) occur infinitely often by the second Borel–Cantelli lemma. Apply this argument separately to raw and standardized events; their successful grid lines need not coincide. Almost surely this holds simultaneously for the countable base, and only finitely many of the two comparison failures occur. For each fixed \(T_n>0\) the actual ratio \(R_n(\mathbf s)\) is continuous on the parameter cube: the sheet is jointly continuous, the integrands are bounded and continuous, and \(g>0\) near the common initial value zero ensures a strictly positive denominator. By (4), for integers \(M,N\ge1\) the set \(\bigcup_{n\ge N}\{\mathbf s:R_n(\mathbf s)>M\}\) is open and dense. Their countable intersection is exactly the claimed dense \(G_\delta\). It has Lebesgue measure zero, by Fubini and the classical ratio ergodic theorem on each fixed Brownian line (as recalled in [Khoshnevisan–Révész–Shi, §4.2, equation preceding (4.2), pp. 16–17](https://www.numdam.org/article/AIHPB_2004__40_1_1_0.pdf#page=16)).

The counterexample also falsifies the unweighted version of the journal Theorem 4.3 with local time as denominator. In fact applying the genuine weighted theorem to \(g\) makes its occupation integral divided by local time tend uniformly to 1, so at each of our exceptional lines the local-time-normalized occupation of \(f\) also has infinite limsup. Thus neither the uniform variant nor the variant which interchanges the limit and supremum can hold for this \(f\). The printed moment discussion at p. 22 is not a trajectory-level counterexample. Its displayed covariance calculation instead yields the exact variance condition \(\int_0^\infty[(\int_u^\infty f)^2+(\int_{-\infty}^{-u}f)^2]\,du<\infty\) for nonnegative integrable \(f\); it does not yield the asserted first-absolute-moment necessity (for example take \(f(x)=(1+x)^{-7/4}\mathbf1_{\{x>0\}}\)). No variance implication is used in this proof.

## 4. The distinction from Fitzsimmons and the actual Wiener-space capacity
The [2001 slides, PDF p. 14](https://www.math.utah.edu/~davar/transparencies/SPS.pdf#page=14), attribute simultaneous fixed-line convergence to Fitzsimmons. The journal's [§5(3), p. 23](https://www.numdam.org/article/AIHPB_2004__40_1_1_0.pdf#page=23) makes a related attribution for the order with limit and supremum interchanged. The actual [Fitzsimmons theorem, Ann. IHP 34 (1998), abstract and Theorem 1.1 at printed pp. 385–386](https://www.numdam.org/item/AIHPB_1998__34_3_385_0.pdf#page=2) concerns the **deterministic semigroup potential ratio**
\[
 \frac{\int_0^T P_t F(x)\,dt}{\int_0^T P_t G(x)\,dt}
\]
outside an \(m\)-polar set of starting states \(x\) for the **same right Markov process** whose semigroup is \(P_t\). It does not concern sample-path occupation ratios simultaneously along the Brownian lines of a sheet. For a one-dimensional Brownian Markov process its starting states are spatial points, not whole Wiener paths. Applied instead to the Ornstein–Uhlenbeck process on Wiener space, the theorem integrates transition expectations in the transverse OU time, not occupation along the Brownian time inside a fixed state path. Representing the latter by a deterministic path shift also would not turn polarity for that shift into OU polarity.

Indeed for \(k=1\) the standardized lines \(O_u(\cdot)=e^{-u/2}W(e^u,\cdot)\) are the stationary Ornstein–Uhlenbeck process on Wiener space. Let \(E\) be the fixed Borel set of paths \(w\) for which the displayed occupation ratio, with \(W(s,t)\) replaced by \(w(t)\), has infinite limsup along \((T_n)\). Every ratio is continuous on the compact-open path space \(C_0(\mathbb R_+)\) because \(g(0)>0\), so \(E\) is Borel. The fixed-line result gives Wiener measure zero, while our standardized-line result gives a dense set of visits to \(E\) in \(u\in[0,\log 2]\), almost surely. Thus from the stationary OU law its first hitting time (the infimum over strictly positive times) is zero, and the infinite-path-space analogue of incomplete 1-capacity, with the hitting-probability normalization of [Khoshnevisan–Révész–Shi, §4.1, pp. 15–16](https://www.numdam.org/article/AIHPB_2004__40_1_1_0.pdf#page=15), is 1 (there is a visit before time one almost surely). The nonuniform simultaneous statement in the slides is therefore genuinely false under their printed hypotheses; this does not contradict Fitzsimmons' theorem.