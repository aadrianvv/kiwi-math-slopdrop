# Two-sided double-exponential resistance fluctuations on the uniformly elliptic square lattice

**Setting.** Give the nearest-neighbor edges of \(\mathbb Z^2\) independent identically distributed resistances with a nonconstant law supported in \([r_-,r_+]\subset(0,\infty)\). Write \(R(x,y)\) for effective resistance. Benjamini's [*Random planar metrics*, ICM 2010, §2](https://www.stat.berkeley.edu/~aldous/206-SNET/Papers/benjamini_rpm.pdf#page=1) mentions the proposed uniform variance bound. This bound is **not new**: Rossignol [*Noise-stability and central limit theorems for effective resistance*, printed p.1095](https://arxiv.org/pdf/1206.3856#page=43) explicitly credits Naddaf–Spencer for order one. Moreover, the endpoint decomposition below is a direct consequence of [Dario–Gu, *Quantitative homogenization of the parabolic and elliptic Green's functions on percolation clusters*, published Theorem 1.2](https://doi.org/10.1214/20-AOP1456), in the \(p=1\) case; see [Schweiger–Zeitouni, Theorem 4.1](https://onlinelibrary.wiley.com/doi/10.1002/cpa.22181) for an explicit restatement. Their good-scale estimate also implies the upper tail bound as explained below. The contribution here is a **matching two-sided double-exponential order lower bound** for every nonconstant bounded resistance law, with a direct proof from flux, single-edge sensitivity, and an independent change of the local environment. It implies nondegeneracy and excludes a Gaussian endpoint limit.

**Theorem.** There is a centered endpoint variable \(F\) of finite moments of all orders such that
\[
 R(0,x)-\mathbb E R(0,x)\ \Longrightarrow\ F+F',
 \qquad |x|\to\infty,
\]
with \(F'\) an independent copy. For each of \(X=F\) and \(X=F+F'\), there are constants \(c,C>0\) (depending on the law) such that, for all sufficiently large \(t\), **separately for both signs**,
\[
 \exp[-C\exp(Ct)]\ \le\ \Pr(\pm X>t)\ \le\ C\exp[-c\exp(ct)].       \tag{1}
\]
In particular the limit is non-Gaussian, and \(\operatorname{Var}R(0,x)\to2\operatorname{Var}F>0\). The upper bound also holds uniformly for the centered finite-separation resistances. No precise inner exponential coefficient is asserted.

## 1. Deterministic potential estimates and the prior endpoint expansion

Use counting measure, conductances \(a_e=1/r_e\), and the positive operator \(\mathcal L f(z)=\sum_{y\sim z}a_{zy}(f(z)-f(y))\). Let \(G_v(v)=0\), \(\mathcal L G_v=\mathbf1_v\) be the sublinear Green potential pinned at \(v\). In the uniformly elliptic square lattice, for all deterministic environments,
\[
 |G_v(y)|\le C\log(2+|y-v|),\qquad
 \operatorname{osc}_{\{r/4\le |y-v|\le 8r\}}G_v\le C
       \quad(r\ge 4).                                            \tag{2}
\]
Here and below the annular constants are independent of location and scale. For completeness use the symmetric lazy kernel \(P=I-\mathcal L/\Lambda\) with \(\Lambda\ge8/r_-\). The pinned potential is \(\Lambda^{-1}\sum_{j\ge0}(P^j(v,y)-P^j(v,v))\). The standard [Delmotte discrete Gaussian upper and parabolic Hölder estimates](https://ems.press/journals/rmi/articles/5107) apply by uniform ellipticity and volume doubling/Poincaré on \(\mathbb Z^2\). For two points \(y,z\) in the displayed annulus, at times \(1\le j\le r^2\) the sum of their kernels from \(v\) is bounded by \(Cj^{-1}e^{-c r^2/j}\); the sum of this bound is \(O(1)\). At \(r^2\le j\le C_0r^2\), use \(C/j\) and choose \(C_0\) fixed sufficiently large. Beyond this use the Hölder bound \(Cj^{-1}(r/\sqrt j)^\alpha\) for the kernel difference, also summable with constant bound. For \(G_v(y)\) itself the early sum against \(P^j(v,v)\) is at most \(C\log(2+|y-v|)\), and the same long-time estimate applies. Finitely many small distances are bounded by the same reasoning. Telescoping the absolutely convergent pinned differences shows the stated Poisson equation. Logarithmic growth suffices to identify this with the Green potential used by Dario–Gu: a difference that is harmonic with logarithmic growth is constant by the elliptic Hölder estimate on arbitrarily large balls, and is zero by pinning.

Write \(\gamma=1/(2\pi\bar a)\) with the effective scalar conductance in Dario–Gu's convention. To use their normalization with conductances at most one, divide the conductances by their deterministic upper bound and divide the resulting Green function by that same bound. Their theorem yields a translation-covariant \(K_v\) and a random scale \(M_v\) such that, uniformly over \(|y-v|\ge M_v\),
\[
 G_v(y)=-\gamma\log|y-v|+K_v+O(|y-v|^{-3/4}),
 \qquad \Pr(M_v>b)\le C e^{-c b^s}
                                                               \tag{3}
\]
for fixed \(s>0\). The exponent \(3/4\) can be replaced by any one fixed exponent below one. Evaluating (3) at a deterministic distance \(\lfloor e^{a t}\rfloor\) with \(a>0\) sufficiently small, and applying (2), shows
\[
 \Pr(|K_v|>t)\le C \exp[-c\exp(c't)]
                                                               \tag{4}
\]
for large \(t\), since on the good-scale event the deterministic \(C\log(2+|y-v|)+\gamma\log|y-v|+O(1)\) bound is less than \(t\). This is an upper bound already implicit in the prior expansion.

Wire the exterior of the Euclidean lattice ball \(B_M(v)\) to a boundary vertex. With \(Z\) the exit location of the walk from this ball, the finite unit-current potential is \(u_M(y)=G_v(y)-\mathbb E_y G_v(Z)\), by the Poisson equation and zero boundary values. Thus
\[
 R_M(v):=R(v,\partial B_M(v))=-\mathbb E_v G_v(Z).
\]
Since \(M\le |Z-v|\le M+1\), (3) gives \(R_M(v)-\gamma\log M\to-K_v\) almost surely and in every finite \(L^p\). For \(L^p\), on \(M\ge M_v\) use the uniform asymptotic, and on its complement use the deterministic \(C\log(2+M)\) bound from (2) and the moments in (4). The same convergence holds under conditioning on any fixed finite-edge event of positive probability by absolute continuity. Define \(F_v=-K_v+\mathbb E K_v\), and \(F=F_0\).

For each fixed pair \(v,w\), \(G_v-G_w\) is a dipole potential tending to the constant \(K_v-K_w\) at infinity by (3), uniformly on growing exit boundaries. Subtract its harmonic boundary extension in growing wired boxes. The two boundary corrections at \(v,w\) tend to the same constant, so the resulting voltage drop is
\[
 R(v,w)=-G_v(w)-G_w(v).
\]
This wired limit equals the ordinary effective resistance on the recurrent uniformly elliptic square lattice. Now (3) and (2) give \(R(v,w)-2\gamma\log|v-w| = -K_v-K_w+o_{L^p}(1)\) for all finite \(p\); the bad scale probability for either endpoint is stretched exponential in their separation. Translates of any \(L^p\) function of the independent environment are asymptotically independent at two far endpoints (approximate by finite-coordinate conditional expectations). This gives the stated endpoint law, centering, and variance convergence. Finally (4) and the dipole formula give the uniform finite-separation upper tail: when \(|v-w|\ge e^{a t}\) use (3), the two endpoint bounds, and the stretched-exponential bad scale at that separation. Otherwise (2) and sufficiently small \(a>0\) give the deterministic bound \(|R(v,w)-\mathbb E R(v,w)|<t\). Adjust constants at small distances.

## 2. A local change shifts the wired resistance by order \(\log R\)

Use the origin, take \(R\ge4\), and let \(D_R\) be the set of lattice edges with both endpoints in the square \([-R,R]^2\). Let \(I_M^\omega\) denote the unit minimizing current from 0 to the wired boundary at Euclidean radius \(M\); throughout take \(M\ge100R\). Uniformly in the environment,
\[
 c\log R\ \le\ \sum_{e\in D_R} \big(I_M^\omega(e)\big)^2
                  \ \le\ C\log R.                               \tag{5}
\]
For the lower bound the disjoint edge cutsets out of the squares \([-j,j]^2\), \(0\le j<R\), each carry signed flux one and have \(8j+4\) edges. Cauchy–Schwarz and summation give the lower bound. For the upper bound write the wired voltage as \(G_0\) minus its harmonic boundary extension. The oscillation of that extension is bounded by a constant by the maximum principle and (2) on the exit boundary. Thus the wired voltage has bounded oscillation on each fixed-ratio annulus about 0. Testing its harmonic equation with \(\chi^2(u_M-b)\) on an annulus away from 0, with \(\chi=1\) on the desired dyadic annulus, supported on a fixed-factor enlargement, and \(|\nabla\chi|\le C/r\) at scale \(r\), gives by the usual edge Cauchy–Schwarz absorption
\(\sum_{\mathrm{annulus}} a_e|\nabla u_M(e)|^2\le C r^{-2}\sum_{\mathrm{enlargement}}(u_M-b)^2\le C\).
Here \(b\) is any one value of \(u_M\) on the enlarged annulus. The \(O(1)\) edges near 0 have bounded gradients directly from (2) and bounded oscillation of the extension. Conductances are bounded, so the same upper bound holds for squared currents, giving (5) after summing annuli covering \(D_R\).

For a single edge \(e\in D_R\) and fixed other conductances, the absolute current through it at any two allowed values of \(r_e\) is comparable with deterministic factor \(r_+/r_-\), including simultaneous vanishing. Indeed changing conductance \(a\) to \(a'\) divides the voltage gradient across \(e\) by \(1+(a'-a)R_\omega(e^-,e^+)\), by the grounded matrix rank-one inverse identity, and multiplies the conductance by \(a'/a\). As \(0\le R_\omega(e^-,e^+)\le1/a\) the current ratio lies between \(\min(1,a'/a)\) and \(\max(1,a'/a)\). All quantities here are on the finite wired network.

Choose an upper-tail subset of the resistance interval with probability \(\pi_+\in(0,1)\) and conditional mean strictly larger than the original. Make an environment \(\omega^+\) by replacing all \(r_e\), \(e\in D_R\), by their quantile coupling to that upper conditional law, using independent uniform variables per edge and leaving the outside fixed. The resulting law is exactly the original law conditioned on the upper event \(A_R^+\) at every edge of \(D_R\). Each \(r_e^+\ge r_e\), and \(\Delta_+:=\mathbb E(r_e^+-r_e)>0\). By the two Thomson test currents,
\[
 \sum_{e\in D_R}(r_e^+-r_e)(I_M^{\omega^+}(e))^2
       \le R_M^{\omega^+}(0)-R_M^\omega(0)
       \le \sum_{e\in D_R}(r_e^+-r_e)(I_M^\omega(e))^2 .
\]
Condition on all quantile uniforms except at \(e\). The single-edge comparison says the squared current at \(\omega^+\), as that last uniform varies, is everywhere at least \((r_-/r_+)^2\) times its conditional average. Consequently the expectation of the lower summand is at least \((r_-/r_+)^2\Delta_+\mathbb E (I_M^{\omega^+}(e))^2\). Applying (5) gives
\[
 0\le R_M^{\omega^+}(0)-R_M^\omega(0)\le C\log R,\qquad
 \mathbb E[R_M^{\omega^+}(0)-R_M^\omega(0)]\ge c_+\log R.           \tag{6}
\]
Make the lower-conditional law \(\omega^-\) analogously, with probability \(\pi_-\in(0,1)\) and strictly negative change in the mean. It gives (6) for the difference \(R_M^\omega(0)-R_M^{\omega^-}(0)\), using \(I^\omega_M\) in its lower bound. This argument does not assume the law has a density, atoms at its extrema, or independent currents.

## 3. Probability of the two tail events

Send \(M\to\infty\) in (6) at fixed \(R\). The laws of the changed environments are conditional laws of fixed positive probability, so §1 gives the needed almost sure and \(L^1\) limits. With the same unconditional centering in all environments, the nonnegative differences \(F(\omega^+)-F(\omega)\) and \(F(\omega)-F(\omega^-)\) are bounded by \(C\log R\) and have expected value at least \(c_\pm\log R\). It follows that each is at least \((c_\pm/2)\log R\) with probability bounded below by a positive constant independent of \(R\). By (4), \(|F(\omega)|\le(c_\pm/4)\log R\) except on a probability tending to zero. Hence the upper-conditioned law has a uniformly positive probability of \(F\ge(c_+/4)\log R\), and the lower-conditioned law has the analogous negative event. Returning to the original law costs only \(\pi_\pm^{|D_R|}\ge e^{-C R^2}\). For each large \(t\), choose the integer \(R=\lceil e^{C_1t}\rceil\) with fixed \(C_1\) large enough for these events to imply the strict thresholds \(F>t\) and \(F<-t\). This is the lower bound in (1). For independent \(F,F'\) the upper bound follows by a union bound, and the lower bound follows, for either sign, from \(\Pr(\pm F>t+D)\Pr(\pm F'\ge-D)\) with one fixed \(D>0\) for which the second factor is positive. The tails prove nondegeneracy and are incompatible with any nondegenerate Gaussian.
