# Persistent membership of the planar mobile infinite component

Start a Poisson cloud of fixed intensity \(\lambda>\lambda_c(a)\) in \(\mathbb R^2\), with independent Brownian motions of generator \(\Delta/2\), and join particles at distance \(<a\). Add the fixed target vertex 0. Write \(T_{\mathrm{nonperc}}\) for the first time 0 is not in an infinite component, and \(T_{\mathrm{perc}}\) for the first time it is. Here \(\lambda_c(r)\) is the homogeneous Gilbert threshold for connection length \(r\), so \(\lambda_c(r)\,r^2\) is independent of \(r\).

Then
\[
 \boxed{
 -\log P(T_{\mathrm{nonperc}}>t)
 \sim \frac{2}{a^2}\frac{t\log\log t}{\log t}.}
 \tag{1}
\]
In the opposite direction we obtain the one-sided bound
\[
 \boxed{
 \limsup_{t\to\infty}\frac{\log t}{t}\big[-\log P(T_{\mathrm{perc}}>t)\big]
 \le 2\pi\big(\sqrt\lambda-\sqrt{\lambda_c(a)}\big)^2 .}
 \tag{2}
\]
No matching converse, rate limit, or exact scale is asserted in (2). The bound strictly improves the no-detection event's coefficient \(2\pi\lambda\).

These statements address the separate question [Peres–Sousi–Stauffer, §5 p. 828](https://alea.impa.br/articles/v10/10-34.pdf#page=16) about whether \(T_{\mathrm{perc}}\) and \(T_{\mathrm{nonperc}}\) satisfy the detection-order relation (5.2). The planar relation is false for \(T_{\mathrm{nonperc}}\), and its actual tail is (1). The companion [planar isolation theorem](peres-sousi-stauffer-sharp-planar-isolation-tail.md) gives the upper bound on this survival probability since \(T_{\mathrm{nonperc}}\le T_{\mathrm{iso}}\). The novel lower bound is the high-intensity local-to-infinite gluing in §2 below. [PSSS 2013, Theorem 1.6 and §4](https://link.springer.com/content/pdf/10.1007/s00440-012-0428-1.pdf#page=5) gives a stretched-exponential upper bound on \(P(T_{\mathrm{perc}}>t)\); (2) is in the other direction. The note at the end distinguishes the stable-process theorem of Gracar–Jahnel–Lüchtrath–Vu from a literally stated recurrent Brownian extrapolation.

## 1. Two static inputs and the likelihood estimate

For the Gilbert graph of connection length \(r\) on intensity \(\mu\) and an added deterministic origin, [Penrose 1991, Theorem 3 and (4.1), (4.7)](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/CA657E4DF36D3E6A45354A7A08F21149/S0001867800023727a.pdf/on_a_continuum_percolation_model.pdf#page=7) gives
\[
 P_\mu(0\not\longleftrightarrow\infty)
       =(1+o(1)) e^{-\pi r^2\mu}\qquad(\mu\to\infty).
 \tag{3}
\]
The connection function \(g(x)=1_{\{|x|\le r\}}\) satisfies their encloses-zero condition with \(h(e)=3r/4\); the deterministic-\(g\) model and added origin are explicit in their §§1–2. Fixed-time strict/weak edges agree almost surely.

For fixed \(\mu>\lambda_c(r)\), let \(Q_L=[-L,L]^2\). With probability at least \(1-Ce^{-cL}\), the union of radius-\(r/2\) discs of the homogeneous Poisson cloud contains an occupied circuit in \(Q_{2L}\setminus \operatorname{int}Q_L\) surrounding \(Q_L\) and itself connected to infinity. Here are details of this consequence of [Ahlberg–Tassion–Teixeira, Theorem 1.2(ii) and rectangle duality (2.3)](https://arxiv.org/pdf/1605.05926#page=5). For any fixed bounded aspect ratio, failure of a large occupied rectangle crossing entails a transverse vacant crossing. Choose \(r''<r\) still supercritical at \(\mu\), by scaling. A vacant path for radius \(r/2\) can be extended at either endpoint by a segment of length \(<(r-r'')/2\) to a deterministic fine mesh point in the vacant set for radius \(r''/2\). Cover the starting side by \(O(L)\) such mesh points and apply the exponential point one-arm bound there to obtain \(Ce^{-cL}\) rectangle failure. Four long-direction crossings in the strips between \(Q_L\) and \(Q_{2L}\) give a circuit: horizontal and vertical crossings intersect in each corner square, and their cyclic concatenation winds around \(Q_L\). For each \(L_j=2^jL\) take this construction and a left-to-right crossing of \([0,5L_j]\times[-L_j/2,L_j/2]\). The latter goes from inside both circuits at scales \(L_j,L_{j+1}\) to outside both, so intersects and joins them. A union bound over \(j\ge0\) gives \(Ce^{-cL}\) for failure of any of these witnesses. This constructs a connected circuit in the first annulus that belongs to an unbounded occupied component. All witnesses are monotone in the point configuration.

We use the exact likelihood method of §2 of the planar isolation companion with an inner plateau radius \(l=l(t)\) growing only polylogarithmically and outer radius \(R=\sqrt t/(\log t)^2\); the horizon is \(H=t+1\). Choose \(h_R=1\) on \(B_l\), \(h_R=0\) off \(B_R\), by normalizing the radial integral of the two cutoff factors against \(dr/r\), with the inner cutoff 0 through \(l\) and 1 from \(2l\), the outer cutoff 1 until \(R/2\) and 0 from \(R\). Thus
\(\int|\nabla h_R|^2=(2\pi+o(1))/\log(R/l)\) and \(\|\nabla h_R\|_\infty=O(1/[l\log(R/l)])\). For plateau intensity \(M\), let
\[
 \phi=\sqrt\lambda+(\sqrt M-\sqrt\lambda)h_R,\quad
 \rho=\phi^2,\quad b=\nabla\log\phi .
\]
Under \(Q\), take Poisson starting intensity \(\rho\) and mark drift \(b\); \(\rho\,dx\) is invariant by the symmetric divergence-form generator. The original law is \(P\). For either \(M=O(\log\log t)\) bounded below by a positive constant, or fixed \(M\in(0,\lambda)\), the argument in that companion gives, uniformly here for \(\delta=(\log\log t)^{-6}\),
\[
 \frac{1}{\delta}\log E_P(dQ/dP)^{1+\delta}
 \le o(t/\log t)+(1+o(1))\frac H2
       (\sqrt M-\sqrt\lambda)^2\int|\nabla h_R|^2 .                       \tag{4}
\]
To see applicability to a growing plateau or depletion, the weighted Nash bound uses only \(\inf\rho\ge c>0,\ \sup\rho\le C\log\log t\). Also \(\int |b|^2\le C(\log\log t)/\log R\) and \(\sup |b|^2\le C(\log\log t)/\log^2R\), since \(\log(R/l)\sim\log R\). Thus the uniform Khasminskii mean is still \(O((\log\log t)^4)\); the fractional-mark-moment bound with the leading factor \(1/2\) and the finite-intensity change of Poisson trajectories are unchanged. The pure starting-intensity term divided by \(\delta\) is \(O(R^2[1+M\log(2+M)])=o(t/\log t)\). In the depleted case this follows by a Taylor bound uniform for \(\rho/\lambda\in[M/\lambda,1]\); the factor \((\rho/\lambda)^\delta\) in the dynamical term is then at most 1. For a measurable sufficient event \(E\), Hölder gives
\[
 -\log P(E)\le (1+\delta)(-\log Q(E))/\delta
               + \delta^{-1}\log E_P(dQ/dP)^{1+\delta}.                  \tag{5}
\]
This change concerns only the finite-intensity set of marks visiting \(B_R\) up to \(H\), even though the Poisson cloud itself is infinite (outside the ball the intensity and motion until hitting agree).

## 2. Positive persistence: an occupied path glued to infinity

Fix \(\varepsilon>0\), use \(M=(1+\varepsilon)\log\log t/(\pi a^2)\), \(L=(\log\log t)^2\), and plateau radius \(l=10L\). Choose \(r<a\) near enough to \(a\) to have \((1+\varepsilon)r^2/a^2>1+\varepsilon/2\) and \(\lambda>\lambda_c(r)\). Choose \(d_0>0\) with \(r+2d_0<a\), and \(\mu\) strictly between \(\lambda_c(r)\) and \(\lambda\). Partition \([0,H]\) into intervals of lengths at most \(\ell=(\log\log t)^{-2}\). For a specific interval, keep only particles moving by at most \(d_0\) from their initial positions throughout the interval. These retained positions at its start are an independently thinned inhomogeneous Poisson process with intensity at least \((1-o(1))\rho(x)\) uniformly: the drift is bounded and the Brownian maximal tail at fixed \(d_0\) vanishes uniformly. For large \(t\), the retained field therefore dominates a homogeneous intensity \(\mu\) globally and a homogeneous intensity \(M'=(1-o(1))M\) on \(B_l\). The two comparisons may use different auxiliary couplings; no independence between the ensuing successes is required.

The event that 0 has a retained \(r\)-path to outside \(Q_{3L}\) using only positions in \(B_l\) has probability at least \(1-(1+o(1))e^{-\pi r^2M'}\), by comparing to the high-density homogeneous graph and taking the first vertex outside \(Q_{3L}\) along a path from 0 to infinity. All these vertices are in \(B_l\) for large \(L\) since the last overshoot is at most \(r\). Separately, with probability \(1-O(e^{-cL})\) the retained graph contains the infinite-connected circuit in the first annulus from §1, by the homogeneous \(\mu\) comparison. The radius-\(r/2\) disc chain of the first path, with the added origin disc, starts inside that circuit and ends outside it. Thus it intersects the circuit; overlapping discs identify connected particles in the combined static radius-\(r\) graph. Every edge used, including those to the origin and those along the infinite component, persists at radius \(a\) throughout the short interval by \(r+2d_0<a\). Consequently the increasing event that the retained radius-\(r\) graph has 0 in an infinite component has failure probability at most \((\log t)^{-1-\varepsilon/3}\) for a single interval, for all \(t\) large.

Poisson association on path space applied to the increasing retained-graph events gives a lower bound for their simultaneous occurrence by the product of their individual probabilities. These events are measurable, e.g. approximate each by the decreasing events of a retained path to increasing radii at its deterministic start; those are increasing finite-region path-space events. The intersection \(E\) ensures \(T_{\mathrm{nonperc}}>t\) with the extra horizon, and
\[
 -\log Q(E)=O(t(\log\log t)^2/(\log t)^{1+\varepsilon/3}).
\]
Thus the first term of (5) is negligible at the scale \(t\log\log t/\log t\). Equations (3)–(5) and the condenser energy give limsup cost at most \((1+\varepsilon)\,2/a^2\) on that scale. Let \(\varepsilon\downarrow0\) and apply \(T_{\mathrm{nonperc}}\le T_{\mathrm{iso}}\) and the sharp isolation result to obtain (1).

## 3. Negative persistence: a subcritical plateau

Fix \(M\in(0,\lambda_c(a))\), choose \(d_0>0\) so small that \(M<\lambda_c(a+2d_0)\), and let \(l=C_0\log t\) in the same tilt. Partition now into intervals of lengths at most \((\log t)^{-2}\). On a given interval, call a particle an intruder if it ever reaches \(B_{l/2+a}\) during the piece and its displacement from its start exceeds \(d_0\) at some time in the piece. Its displacement is bounded by the supremum of its driving Brownian motion plus the deterministic drift bound on the piece. Campbell and the Gaussian maximal tail bound the probability of any intruder by
\[
 C\,E[(l+1+S)^2\,1_{\{S>d_0/2\}}]=O(t^{-10}),
\]
where \(S=\sup_{u\le(\log t)^{-2}}|W_u|\); the constant may depend on fixed \(M,\lambda,a,d_0,C_0\). In detail, \(\rho\le\lambda\), the uniform drift displacement is \(o(1)\), and for each Brownian driver the volume of initial positions of a mark reaching the inner ball is at most \(C(l+1+S)^2\). The Brownian drivers at the start of the piece are available by the strong Markov property (the times here are deterministic) and are independent of their mark's start.

Without an intruder, any infinite connection from 0 during the piece yields a static radius-\((a+2d_0)\) connection at the start from 0 to outside \(B_{l/2-d_0}\) using only positions inside \(B_l\): stop the dynamic path at its first point beyond radius \(l/2\), so the last point overshoots by at most \(a\). The plateau starting field is homogeneous intensity \(M\) inside \(B_l\). By [Duminil-Copin–Raoufi–Tassion's subcritical exponential arm bound, Theorem 2](https://arxiv.org/pdf/1805.00695#page=3) for bounded radii, the static connection has probability at most \(Ce^{-cl}\), uniformly. For the added origin, compare the ordinary occupied arm from one of finitely many margin mesh points in a fixed ball around it, slightly increase the radius still subcritically, or use Mecke for an initial neighbor and the ordinary Palm arm shifted to that neighbor. The radius margin is available since \(M<\lambda_c(a+2d_0)\) strictly. Specifically, the first Poisson vertex of a path is within \(a+2d_0\) of 0; disc radius \((a+2d_0)/2\) at that vertex supplies a deterministic positive-size starting disk in occupied space. A fixed mesh inside the neighbor region with spacing smaller than this disc radius hits every such disk. A union bound on the occupied one-arm events at these deterministic locations thus suffices.

Choose \(C_0\) large so that \(Ce^{-cl}=O(t^{-10})\). Requiring both the absence of the static connection and of intruders on every piece gives a measurable sufficient event \(E\subset\{T_{\mathrm{perc}}>t\}\) with \(Q(E)=1-O(t^{-8})\) by the union bound. Now (4)–(5) give
\(\limsup [-\log P(T_{\mathrm{perc}}>t)]/(t/\log t)\le2\pi(\sqrt\lambda-\sqrt M)^2\).
Send \(M\uparrow\lambda_c(a)\). This proves (2), without inferring an upper bound on the survival probability.

### Scope note on a later extrapolation

[Gracar–Jahnel–Lüchtrath–Vu, arXiv:2602.22109, Theorem 2.5/Remark 2.6, p. 6](https://arxiv.org/pdf/2602.22109#page=6) prove a percolation upper-tail bound with arbitrarily slowly diverging correction \(f(t)\) in the regime \(\alpha<2\), then remark on extending it to the Brownian endpoint. This extrapolation cannot include the recurrent planar Brownian case with deterministic radius and a fixed target: even the previously known implication \(T_{\mathrm{det}}\le T_{\mathrm{perc}}\) and exact \(P(T_{\mathrm{det}}>t)=\exp[-(2\pi\lambda+o(1))t/\log t]\) contradict choosing \(f(t)=\log\log t\). A deterministic rescaling to their speed-two Brownian convention only changes the coefficient, not the contradiction. This observation does not contradict their stated \(\alpha<2\) theorem.