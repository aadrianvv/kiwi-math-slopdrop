# Maz’ya Problem 30 (§5.9): infinite mass off every finite-capacity set does not ensure essential self-adjointness

**Scope.** For every \(n\ge3\) there is a strictly positive \(C^\infty\) density \(\rho\) on \(\mathbb R^n\) such that
\[
           \int_{\mathbb R^n\setminus F}\rho(x)\,dx=\infty
\]
for every closed \(F\) of finite Newtonian capacity, but the minimal operator \(A=-\rho^{-1}\Delta\) in \(L^2(\rho\,dx)\) is not essentially self-adjoint. This answers the negative clause of [Maz’ya, *Seventy Five (Thousand) Unsolved Problems*, §5.9, preprint p.17](https://users.mai.liu.se/vlama82/pdf/Problems2018l_0312.pdf#page=17), published as [Problem 30 following (5.9)](https://link.springer.com/article/10.1007/s00020-018-2460-8). Section 3 gives an explicit sharp sufficient criterion **among conditions depending only on the spherical harmonic-mean profile** of the weight. It is not a characterization of all anisotropic weights.

Maz’ya assumes \(0<\rho\in L^1_{\rm loc}\), states (5.9) for all closed sets of finite harmonic capacity, and uses “self-adjointness” without printing an operator domain in this paragraph. We use closure of the operator on \(C_c^\infty(\mathbb R^n)\) for smooth positive \(\rho\); the sign of \(\Delta\) is immaterial. This is the minimal-operator reading, not the always-existing Friedrichs extension. The [primary Eidus 1991 JFA paper](https://www.sciencedirect.com/science/article/pii/002212369190117N) explicitly distinguishes the corresponding minimal operator from its Friedrichs extension and studies deficiency and spectral phenomena, especially for densities decreasing at infinity. Maz’ya’s [14] instead refers to [Eidus’s 1990 JDE filtration paper](https://www.sciencedirect.com/science/article/pii/002203969090081Y) for the weaker infinite-total-mass necessity; the list refers to Maz’ya’s 2011 *Sobolev Spaces*, §17.1, for the strengthened necessary condition. Targeted searches found no direct prior counterexample to (5.9); the publicly readable Eidus publisher records were checked, not the entire texts, and radial necessity is not asserted new.

## 1. Thin shells with a positive global defect function

Let \(G\nu=\Phi*\nu\), where \(\Phi(x)=c_n|x|^{2-n}\) is the fundamental solution of \(-\Delta\). Set \(\epsilon_j=2^{-j-8}\) and \(\delta_j=\epsilon_j/(n-2)\) for \(j\ge1\). About centers \(x_j\) to be selected let \(\phi_j\ge0\) be a nonzero smooth radial density compactly supported in \(1<|x-x_j|<1+\delta_j\). Scale it so \(g_j=G(\phi_j\,dx)\) is 1 on \(B(x_j,1)\). Indeed Newton’s shell identity gives
\[
 g_j(x)=c_n\int\max(|x-x_j|,|y-x_j|)^{2-n}\phi_j(y)\,dy.
\]
It follows that \(c_n^{-1}\le\int\phi_j\le c_n^{-1}(1+\delta_j)^{n-2}\), \(0<g_j\le1\), \(g_j\ge(1+\delta_j)^{2-n}\ge1-\epsilon_j\) on the support of \(\phi_j\), and \(g_j(x)\le C_n |x-x_j|^{2-n}\) for \(|x-x_j|\ge2\).

Take \(\phi_0(x)=a e^{-|x|^2}\) with \(a>0\) small enough that \(g_0=G(\phi_0\,dx)\le1/8\) globally. The convolution is bounded since the Newtonian kernel is locally integrable and bounded outside the unit ball; it tends to zero at infinity by separating \(|y|\le |x|/2\), the region \(|x-y|<1\), and the remaining Gaussian tail. Choose \(R>2\) so \(g_j\le1/4\) whenever \(|x-x_j|\ge R\), uniformly in \(j\). Inductively place the centers tending to infinity so all mutual distances exceed \(2R+4\), \(g_0\le\epsilon_j/8\) on \(B(x_j,R)\), and \(C|x_i-x_j|^{2-n}\le\epsilon_i\epsilon_j\) for distinct \(i,j\), where \(C\) is bigger than both \(2^{n-2}C_n\) and \(2^{n-2}c_n\). At each step this imposes only finitely many distance thresholds and one tail bound.

Define
\[
 u=1-g_0-\sum_{j\ge1}(1-\epsilon_j)g_j,\qquad
 f=\phi_0+\sum_{j\ge1}(1-\epsilon_j)\phi_j .
\]
On each compact set the tail of the potential sum converges uniformly by comparison with the distances to \(x_1\) and the summable \(\epsilon_j\); that tail is harmonic locally once its shell supports are outside. Thus \(u\) is smooth, and \(\Delta u=f\). To check positivity globally, let \(x_k\) be a nearest center to \(x\), which exists since the centers escape to infinity. For \(j\ne k\), \(|x-x_j|\ge|x_k-x_j|/2\), so \(\sum_{j\ne k}g_j(x)\le\epsilon_k\sum_j\epsilon_j\le\epsilon_k/256\). If \(x\in B(x_k,R)\), the background costs at most \(\epsilon_k/8\), whereas \(1-(1-\epsilon_k)g_k(x)\ge\epsilon_k\). Thus \(u\ge 3\epsilon_k/4\) there. If \(x\) is outside these balls, \(g_k(x)\le1/4\) and \(g_0(x)\le1/8\), giving \(u>1/2\). On shell \(j\) in addition \(u\le 1-(1-\epsilon_j)g_j\le2\epsilon_j\).

Now put \(\rho=f/u\). It is smooth and strictly positive everywhere, and
\[
 \int u^2\rho\,dx=\int u f\,dx
 \le \int\phi_0\,dx +2\sum_{j\ge1}\epsilon_j\int\phi_j\,dx<\infty .
\]
Integration by parts against \(C_c^\infty\) shows \(u\in\operatorname{dom} A^*\) and \(A^*u=-u\). On the other hand \(A\) is nonnegative and symmetric on that core since \(\langle Ah,h\rangle_{L^2(\rho)}=\int|\nabla h|^2dx\). If its closure were self-adjoint it would be nonnegative and equal to \(A^*\), impossible for this nonzero \(u\).

## 2. Arbitrary finite-capacity exceptional sets

Use Newtonian capacity with kernel \(\Phi\), so any compactly supported positive measure \(\nu\) on \(F\) gives \(\operatorname{cap}(F)\ge \nu(\mathbb R^n)^2/\int G\nu\,d\nu\); changing the normalization does not change finiteness. Suppose \(F\) captures at least half the \(\phi_j\)-mass for \(N\) distinct \(j\). Set \(\nu_j=\mathbf 1_F\phi_j\,dx\) for those \(j\). These compactly supported measures each have mass at least \(1/(2c_n)\) and bounded above by a dimension-dependent constant. Their self-energies are bounded above by \(\int g_j\phi_j\le\int\phi_j\); their cross energies are at most \(C_n'\epsilon_i\epsilon_j\), by the separation of the supports and the chosen pair distance bound. Thus \(\nu=\sum\nu_j\) has mass at least \(N/(2c_n)\) and energy at most \(C_n''(N+1)\). Its support is a compact subset of \(F\) because \(F\) is closed. Letting \(N\) grow shows that finite-capacity \(F\) can capture half the mass on only finitely many shells. Every remaining shell contributes at least \(c'_n/\epsilon_j\) to \(\int_{F^c}\rho\,dx\), by \(u\le2\epsilon_j\) and \(f\ge(1-\epsilon_j)\phi_j\). The shells are disjoint, proving (5.9).

## 3. Sharp sufficient test at the level of spherical harmonic means

For a smooth positive density let \(h_\rho(r)=(\fint_{\mathbb S^{n-1}}\rho(r\theta)^{-1}\,d\theta)^{-1}\). A sufficient condition for essential self-adjointness is
\[
                    \int_1^\infty r^{n-1}h_\rho(r)\,dr=\infty.       \tag{*}
\]
It makes no requirement that \(\rho\) be radial or that it have a uniform pointwise lower envelope on spheres. Indeed, for nonnegative symmetric \(A\), essential self-adjointness is equivalent to \(\ker(A^*+1)=0\), by closed range of \(\overline A+1\) and the criterion of surjectivity at a strictly negative real number. An element \(v\) of this kernel solves \(\Delta v=\rho v\) distributionally and is smooth by elliptic regularity. If nonzero, the spherical means of \(|v|\) are bounded below by a positive constant for all sufficiently large radii: \(|v|\) is subharmonic by the modulus inequality and its spherical mean is nondecreasing. By weighted Cauchy–Schwarz on each sphere,
\[
 \fint |v(r\theta)|^2\rho(r\theta)\,d\theta\ \ge\
 h_\rho(r)\big(\fint |v(r\theta)|\,d\theta\big)^2.
\]
Condition (*) contradicts \(v\in L^2(\rho\,dx)\).

Conversely, for a smooth positive radial weight \(r\mapsto\rho(r)\) with finite integral in (*), the regular solution of \((r^{n-1}U')'=r^{n-1}\rho(r)U\), \(U(0)=1,U'(0)=0\), is positive and nondecreasing by the integral equation. Integrating twice gives
\[
  U(r)=1+\frac{1}{n-2}\int_0^r s\big[1-(s/r)^{n-2}\big]\rho(s)U(s)\,ds .
\]
This Volterra equation also establishes global existence and uniqueness (then standard elliptic regularity at zero). Since \(\int_0^\infty s\rho(s)\,ds<\infty\), Gronwall makes \(U\) bounded. It is therefore a nonzero element of \(\ker(A^*+1)\). Finally every positive smooth profile on \(r\ge1\) arising as some \(h_\rho\) can be realized there by a smooth positive radial density: keep the profile for \(r\ge1\), use its existing smooth positive continuation near 1, and splice to a positive constant toward zero. Thus when (*) fails there is always a non-essentially-self-adjoint smooth weight with exactly that same profile on \(r\ge1\). This is the stated profile-level sharpness, not a necessity statement for a prescribed nonradial weight.
