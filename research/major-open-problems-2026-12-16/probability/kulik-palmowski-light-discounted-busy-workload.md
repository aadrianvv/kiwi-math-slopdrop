# Exact light-tailed discounted workload for Poisson input: Kulik–Palmowski Open Problem 4.2, linear utility

**Scope and priority.** This addresses the **light-tailed Open Problem 4.2** in Kulik–Palmowski, Queueing Systems 68 (2011), 275–284, [§4.2, displayed question at the bottom of PDF p.6](https://arxiv.org/pdf/1102.1095#page=6), referring back to [§3, p.4](https://arxiv.org/pdf/1102.1095#page=4), which assumes a stable \(GI/GI/1\) and a finite positive exponential moment of service. It is distinct from their identically numbered heavy-tail conjecture. We take Poisson input and linear utility \(f(w)=w\). At a generic busy start, we solve all service tails of power–exponential form, including every gamma service and all finite mixtures of gamma services. At a stationary observation, we solve every \(M/G/1\) with a Cramér root strictly inside the service moment domain, including all these tails and bounded service. No arbitrary renewal inputs, nonlinear utility, or all light-tailed generic-start services are claimed. The distinction between generic and stationary-forward busy times is necessary because §2's literal stationarity and equation (5)'s generic busy-period convention do not match. The exogenous Poisson shot-noise transform, Lévy measure, and gamma specialization are classical ([Iksanov–Jurek (2003)](https://arxiv.org/abs/math/0111069)); the observation below is a tail-equivalence through the endogenous empty time, not a novelty claim for that transform or for saddlepoint inversion. Targeted searches for the original light question, the stopped discounted workload, and its Poisson gamma case did not locate this killed-tail equivalent.

## 1. Statements and the stopping reduction

Let the rate-one server have Poisson arrival rate \(\lambda>0\) and i.i.d. positive service marks \(B\), with \(0<\rho=\lambda\mathbb EB<1\). At time zero let \(X\) be the workload already present, independent of future input. Either \(X=B_0\) is the one starting service, an independent copy of \(B\), or \(X=W_0\) is the stationary workload at a typical time. Denote the next empty time by \(\tau\) (zero if initially empty), and put
\[
 I_\theta=\int_0^\tau e^{-\theta t}W(t)\,dt,\quad
 V=\sum_{T_i>0}e^{-\theta T_i}B_i,\quad S=X+V,\qquad \theta>0 .
\]
All sums over future input are exogenous, even after the empty time. With \(M_V(u)=\mathbb E e^{uV}\), their standard formulas, directly from the Poisson exponential formula and \(z=e^{-\theta t}B_i\), are
\[
 \log M_V(u)=\int_0^\infty(e^{uz}-1)\nu(dz),\qquad
 \nu(dz)=\frac{\lambda}{\theta}\frac{\Pr(B>z)}z\,dz.                         \tag{1}
\]

**Generic busy start.** Suppose \(\Pr(B>y)\sim A y^{m-1}e^{-\mu y}\) with \(A,m,\mu>0\). Then
\[
 \Pr(I_\theta>x)\sim\Pr(S>\theta x+1/\theta)\sim
                  e^{-\mu/\theta}\mathcal T(\theta x),                     \tag{2}
\]
where the following are explicit equivalent functions for the upper tail of \(S=B_0+V\):
\[
\begin{array}{ll}
0<m<1: & \mathcal T(y)=M_V(\mu)\Pr(B>y);\\[2pt]
m=1: & \displaystyle \mathcal T(y)=
    \frac{A}{\Gamma(1+q)}e^{-\mu y} M_V(\mu-1/y),
    \qquad q=\lambda A/\theta;\\[4pt]
m>1: & \displaystyle \mathcal T(y)=
    \frac{\exp(K(u_y)-u_y y)}{u_y\sqrt{2\pi K''(u_y)}},\qquad
    K(u)=\log \mathbb E e^{u B}+\log M_V(u),\quad K'(u_y)=y,\quad u_y<\mu .
\end{array}                                                               \tag{3}
\]
The formula for \(m=1\) allows slowly varying corrections to the polynomial prefactor; the hypotheses only specify a tail equivalent. In particular when \(B\sim{\rm Exp}(\mu)\), \(S\) is gamma with shape \(1+\lambda/\theta\) and rate \(\mu\), and
\[
 \Pr(I_\theta>x)\sim \frac{e^{-\mu/\theta}}{\Gamma(1+\lambda/\theta)}
                      (\mu\theta x)^{\lambda/\theta}e^{-\mu\theta x}.         \tag{4}
\]

**Stationary observation.** If some \(\kappa>0\) satisfies
\(\lambda(\mathbb Ee^{\kappa B}-1)=\kappa\) and \(\mathbb E e^{(\kappa+\epsilon)B}<\infty\) for some \(\epsilon>0\), then
\[
 \Pr(I_\theta>x)\sim
 \frac{(1-\rho)M_V(\kappa)}{\lambda\mathbb E[B e^{\kappa B}]-1}
                      e^{-\kappa(\theta x+1/\theta)}.                       \tag{5}
\]
All tails in (2) satisfy this stationary hypothesis: the service mgf diverges at \(\mu\), and strict convexity and the negative derivative at zero cross \(u=\lambda(M_B(u)-1)\) once in \((0,\mu)\).

**Common reduction.** Up to the first empty time the workload is \(X-t+\sum_{0<T_i\le t}B_i\). At emptying it hits zero continuously (there is almost surely no arrival tie), and \(\tau\ge X\). Integrating \(d(e^{-\theta t} W(t))\) up to that time gives the exact identity
\[
 \theta I_\theta=S-1/\theta+e^{-\theta\tau}/\theta
                    -\sum_{T_i\ge\tau}e^{-\theta T_i}B_i.                   \tag{6}
\]
It also holds on \(X=\tau=0\). The origins can now be treated by two facts about their exogenous \(S\): for some \(\gamma>0\),
\[
 \frac{\Pr(S>y+a_y)}{\Pr(S>y)}\to e^{-\gamma a}\quad(a_y\to a\in\mathbb R),
 \quad
 \Pr(S>y,X\le H(y))=o(\Pr(S>y)),\quad H(y)=C\log y                          \tag{7}
\]
with any fixed \(C>0\). The constants are \(\gamma=\mu\) or \(\kappa\), respectively. To apply (6) take \(H(y)=(2/\theta)\log y\). On \(X>H(y)\), the positive error is at most \(y^{-2}/\theta\), and the magnitude of the negative error is bounded by the exogenous sum after \(H(y)\), of law \(y^{-2}V'\) by Poisson stationarity. For any fixed \(v>0\) in the moment domain of \(V'\), its chance to exceed \(y^{-1/2}\) is at most \(M_V(v)e^{-v y^{3/2}}\), negligible relative to \(\Pr(S>y)\) (already \(X\) has at least an exponential-order lower tail). If \(X\le H(y)\), a large killed area implies \(S>y\), since \(I_\theta\le S/\theta\) by (6). Now sandwich \(\Pr(\theta I_\theta>y)\) between the shifted tails of \(S\) at \(y+1/\theta+O(y^{-1/2})\) and \(y+1/\theta-O(y^{-2})\), with the negligible errors just estimated. This proves the stopping equivalence from (7); it does not assume independence between \(S\) and the empty time.

## 2. Generic start: \(0<m\le1\)

Put \(g(t)=e^{\mu t}\Pr(B>t)\) for \(t\ge0\), and \(g(t)=e^{\mu t}\) for \(t<0\). Thus \(g\) is bounded when \(m\le1\), and \(g(t)\sim A t^{m-1}\) as \(t\to\infty\). For the positive measure \(U(dv)=e^{\mu v}\Pr(V\in dv)\), independence gives
\[
 e^{\mu y}\Pr(S>y)=\int_{[0,\infty)}g(y-v)\,U(dv).                            \tag{8}
\]
The portion corresponding to \(B_0\le H(y)\) is bounded by this integral over \(v\ge y-H(y)\).

If \(m<1\), \(M_V(\mu)<\infty\) by (1). Under the tilted probability \(U/M_V(\mu)\), the subordinator law has Lévy measure \(e^{\mu z}\nu(dz)\). Separate its jumps at 1. The small-jump law has every exponential moment, because its support in the Lévy measure is bounded and \(\int_0^1 z\nu(dz)<\infty\). The large-jump law is compound Poisson; its jump density is at most \(C(1+z)^{-p}\) with \(p=2-m>1\). Its continuous part has that same density bound: for an \(n\)-fold density convolution at \(v\), at least one coordinate is at least \(v/n\), giving the bound \(C n(1+v/n)^{-p}\le C n^{p+1}(1+v)^{-p}\) by integrating out the others and summing the choices. Poisson averaging preserves the bound. After convolution with the small-jump variable, this density envelope is unchanged up to its constant (split that variable at \(v/2\)); the large-jump atom at zero leaves a finite exponentially light measure.

In (8), the part \(v\le y/2\) is asymptotic to \(M_V(\mu)g(y)\) by bounded convergence on the tilted probability: \(g(y-v)/g(y)\) is uniformly bounded in that range and tends to one for fixed \(v\). The part \(y/2<v\le y\) is bounded by \(C y^{-p}\int_0^{y/2}g(s)\,ds+O(e^{-c y})=O(y^{2m-2})+O(e^{-c y})=o(g(y))\). For \(v>y\) the factor \(e^{-\mu(v-y)}\) bounds the integral by \(O(y^{-p})+O(e^{-c y})\). Hence (3) and the second fact in (7) hold; the first follows from the tail equivalent.

If \(m=1\), use (1) and \(\Pr(B>z)e^{\mu z}\to A\). For every fixed \(d>0\),
\[
 \log\frac{M_V(\mu-d\delta)}{M_V(\mu-\delta)}
 =\frac{\lambda}{\theta}\int_0^\infty
  (e^{-d s}-e^{-s})\,\Pr(B>s/\delta)e^{\mu s/\delta}\frac{ds}{s}
 \longrightarrow-q\log d
\]
by dominated convergence. By Karamata's Laplace–Stieltjes Tauberian theorem for positive measures,
\(U([0,y])\sim M_V(\mu-1/y)/\Gamma(1+q)\), regularly varying of index \(q>0\). In (8), the contribution \(v\le y-H\) can use \(g(y-v)=A+o_H(1)\) uniformly as fixed \(H\to\infty\); the mass between \(y-H\) and \(y\) is \(o(U([0,y]))\), also for \(H=o(y)\). For \(v>y\), fix an integer cutoff \(L\), use the negligible mass between \(y\) and \(y+L\), and bound the rest by summing the factors \(e^{-\mu j}\) against \(U([0,y+j+1])/U([0,y])\le C(1+j)^{q+1}\) by Potter's bound. Then \(L\to\infty\). This proves (3) and shows the mass corresponding to \(B_0\le C\log y\) is negligible. Regular variation of \(U([0,y])\) gives the shift relation in (7). For exponential service (1) gives \(M_V(u)=(1-u/\mu)^{-\lambda/\theta}\), which yields (4).

## 3. Generic start: \(m>1\), tilted local density and the initial mark

Write \(K_V=\log M_V\), \(c=\lambda A/\theta\), and \(\delta=\mu-u\downarrow0\). By (1), scaling its tail integral gives
\[
 K_V^{(j)}(u)\sim c\,\Gamma(m-1+j)\delta^{-(m-1+j)}\quad(j=1,2,3).
\]
Here the asymptotic density of the tilted Lévy measure is \(c z^{m-2}e^{-\delta z}\) for large \(z\). Also \(M_B(u)=1+u\int_0^\infty e^{u z}\Pr(B>z)\,dz\sim \mu A\Gamma(m)\delta^{-m}\). Differentiating that integral shows that under the exponential tilt of \(B\), its mean is \(O(\delta^{-1})\) and its variance \(O(\delta^{-2})\). Consequently \(K'\) is strictly increasing to infinity and at its large-\(y\) solution \(u=u_y\),
\[
 y\sim c\Gamma(m)\delta^{-m},\qquad
 \sigma^2=K''(u)\sim K_V''(u)\asymp\delta^{-(m+1)}.
\]
Under the probability tilt \(d\mathbb P_u=e^{uS-K(u)}\,d\mathbb P\), \(B_0,V\) remain independent and \(V\) has Lévy measure \(e^{uz}\nu(dz)\). The centered rescaled \(V\) has limiting unit-normal characteristic function: use the exponential Taylor remainder bounded by \(|t|^3 K_V^{(3)}(u)/(6\sigma^3)=O(|t|^3\delta^{(m-1)/2})\). The centered rescaled \(B_0\) tends to zero in \(L^2\). Thus \((S-y)/\sigma\) has the same limiting characteristic function.

Here a local limit rather than weak convergence is essential. The tilted Lévy density on \([\delta^{-1},2\delta^{-1}]\) is bounded below by \(c_0\delta^{2-m}\) for a fixed \(c_0>0\). Split off this constant density, independently of the remainder. Its jump count is Poisson with mean \(\ell=c_0\delta^{1-m}\to\infty\), and its marks are uniform on that interval. On the event \(D=\{\text{count}\ge\ell/2\}\) the subprobability characteristic function of either rescaled variable \(V\) or \(S\) is bounded in modulus by
\[
 \left|\frac{\sin(t/(2\delta\sigma))}{t/(2\delta\sigma)}\right|^{\ell/2}.
\]
Indeed condition on this count and use independence of all other contributions. The mass of \(D^c\) is \(O(e^{-c_1\ell})\). These bounds give \(L^1\) convergence of the characteristic function of the centered, rescaled \(S\) restricted to \(D\) to \(e^{-t^2/2}\). To check the tails, \(\delta\sigma\asymp\sqrt\ell\); for \(|t|\le c_2\delta\sigma\) the displayed bound is \(e^{-c_3t^2}\). When \(|t|/(2\delta\sigma)\) is in a fixed compact interval away from zero its supremum is a fixed number below one. Beyond any fixed ratio \(R>1\), integrate the bound \((|t|/(2\delta\sigma))^{-\ell/2}\); this tail, too, tends to zero. Fourier inversion therefore gives a subprobability density \(p_{S,u,D}\) with
\[
 \sup_z\left|\sigma p_{S,u,D}(y+\sigma z)-(2\pi)^{-1/2}e^{-z^2/2}\right|
 \longrightarrow0 .
\]
The same integrable-envelope estimate, without needing a limit, gives \(\sup_v p_{V,u,D}(v)\le C/\sigma\).

Undoing the tilt, integrate \(e^{-u v} p_{S,u,D}(y+v)\) over \(v\ge0\). The local limit and bounded convergence after multiplication by \(\sigma\) give \(1/(u\sqrt{2\pi}\sigma)\,(1+o(1))\); the \(D^c\) contribution is \(o(1/\sigma)\). This is exactly (3). If one additionally imposes \(B_0\le H(y)=C\log y\), condition on that mark under the tilt and instead use the uniform bound on the good-event density of \(V\); the integral is at most \(C\mathbb P_u(B_0\le H)/(u\sigma)\) plus \(O(e^{-c_1\ell})\). This tilted probability vanishes: its numerator is at most \(1+u\int_0^H e^{u z}\Pr(B>z)\,dz=O(1+H^m)\), its denominator is of order \(\delta^{-m}\), and \(\delta\asymp y^{-1/m}\). This proves the second fact of (7). Finally \(K(u_y)-u_y y\) has derivative \(-u_y\to-\mu\), and the saddlepoint variance prefactor has ratio one after any bounded change of \(y\), by the displayed power equivalents. This proves the first fact of (7).

## 4. Stationary observation: Cramér coefficient and the same stopping rule

The Pollaczek–Khinchine transform (also obtained by stationary drift of \(e^{-uW}\)) represents \(W_0\) as geometric with parameter \(1-\rho\) in number of independent equilibrium-service summands of cdf \(F_e\). The exponentially tilted measure \(H(dz)=\rho e^{\kappa z}F_e(dz)\) is a probability law, nonlattice because \(F_e\) has a density, of finite mean
\[
 m_H=\frac{\lambda\mathbb E[B e^{\kappa B}]-1}{\kappa}>0.
\]
Indeed \(\rho M_{F_e}(u)=\lambda(M_B(u)-1)/u\), and the positive root is crossed strictly by convexity. Thus
\( e^{\kappa v}\Pr(W_0\in dv)=(1-\rho)\sum_{n\ge0}H^{*n}(dv)\).
By the nonlattice renewal theorem this gives
\[
 \Pr(W_0>y)\sim\frac{1-\rho}{\kappa m_H}e^{-\kappa y}.
\]
Explicitly apply Blackwell to the shifted renewal measure on bounded intervals to the right of \(y\), then integrate \(e^{-\kappa(v-y)}\). The tail of this integral is uniformly small by the uniform bound on renewal mass in length-one intervals (first subsequent epoch plus a fresh renewal count with finite mean).

Since \(V\) has an exponential moment at some number greater than \(\kappa\), independent convolution with \(W_0\) multiplies this tail equivalent by \(M_V(\kappa)\), by dominated convergence with the global bound \(C e^{-\kappa(y-V)}\). Also \(\{W_0\le C\log y,\ S>y\}\) requires \(V>y-C\log y\), whose higher-moment Chernoff bound is \(o(e^{-\kappa y})\). This proves (7) in this setting, so (6) yields (5).
