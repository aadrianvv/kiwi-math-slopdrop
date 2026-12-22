# Ryabogin–Yaskin–Zvavitch, Question 15: maximal sections that bisect the surface area

**AI-generated research draft. Not peer reviewed.**

**Source question.** [Ryabogin–Yaskin–Zvavitch survey, §8, Question 15, p. 9](https://www.math.ualberta.ca/~vladyaskin/papers/RYZ_survey.pdf). "Let \(t_K(\xi)\) be such a function on the sphere that \(A_{K,\xi}(t_K(\xi))=\max_{t\in\mathbb R}A_{K,\xi}(t)\). Assume that for every \(\xi\in S^{n-1}\) the hyperplane \(\{\xi^\perp+t_K(\xi)\xi\}\) divides the surface of \(K\) into two parts of equal area. Is \(K\) centrally symmetric?" Here \(A_{K,\xi}(t)=\mathrm{vol}_{n-1}(K\cap(\xi^\perp+t\xi))\).

**Verdict: PARTIAL. The question for all convex bodies stays open.** No counterexample was found.

**Proved here** (hypothesis (H): in every direction *some* maximum-volume section bisects the surface area):

* **Theorem A.** Let \(K\subset\mathbb R^4\) be a convex body of revolution about a line (invariant under all rotations fixing the line). If (H) holds, \(K\) is centrally symmetric. No smoothness, strict convexity or closeness to a ball is assumed.
* **Theorem B.** Let \(d\ge3\) and let \(K\subset\mathbb R^d\) be a convex body of revolution whose boundary is a real-analytic hypersurface. If (H) holds, \(K\) is centrally symmetric.

**Not claimed.** Nothing for bodies that are not bodies of revolution; nothing for non-analytic bodies of revolution when \(d\ne4\). Sections 4–6 are floating-point exploration and heuristics, not proofs.

**Earlier work in the repository.** `major-open-problems-2026-12-16/geometry/ryabogin-yaskin-zvavitch-surface-bisecting-maximal-sections-near-ball.md` treats bodies \(C^k\)-close to a ball. It stops there because it absorbs the operator \(f\mapsto aH\sigma'(f)\) as a perturbation of its value at the ball. It is not used below. Two web searches found no published solution; this was not an exhaustive literature search.

## 1. Proof of Theorem A

**Coordinates.** Write points as \((y,z)\in\mathbb R^3\times\mathbb R\), with the \(z\)-axis as axis. \(K=\{a\le z\le b,\ |y|\le r(z)\}\), \(r\) concave, \(R=\max r>0\). Let \([p,q]=\{r=R\}\) (possibly \(p=q\)). For \(0\le s\le R\) put
\[
z_+(s)=\max\{z:r(z)\ge s\},\qquad z_-(s)=\min\{z:r(z)\ge s\}.
\]
\(z_+\) is concave and nonincreasing, \(z_-\) convex and nondecreasing, and \(K=\{|y|\le R,\ z_-(|y|)\le z\le z_+(|y|)\}\). Both are locally Lipschitz on \([0,R)\) and continuous at \(R\), with \(z_-(R)=p\), \(z_+(R)=q\). (At \(0\): a finite, monotone concave function on \([0,R)\) that is maximal at \(0\) has bounded slope near \(0\). At \(R\): the sets \(\{r\ge s\}\) decrease to \([p,q]\).) Put
\[
m=\tfrac12(z_++z_-),\quad h=z_+-z_-,\quad \sigma_\pm=\sqrt{1+z_\pm'^2},\quad \Lambda=\sigma_++\sigma_-,\quad \delta=\sigma_+-\sigma_- .
\]
So \(h>0\) on \([0,R)\), and \(h\) is concave and nonincreasing.

**Step 1: the maximal sections.** For \(\beta>0\) consider hyperplanes \(y_1=\ell(z)=\alpha+\beta z\). Their section volume is \(\pi\sqrt{1+\beta^2}\,G(\alpha)\) with \(G(\alpha)=\int_a^b(r^2-\ell^2)_+dz\), since the slice at height \(z\) is a disk of radius \(\sqrt{r^2-\ell^2}\) in \((y_2,y_3)\). At a maximum \(G>0\), so the line \(y_1=\ell(z)\) meets the interior of the planar convex set \(M=\{|y_1|\le r(z)\}\), and the same holds for nearby \(\alpha\). Then \(\{|\ell|<r\}\) is an interval \((c_-,c_+)\) up to endpoints and \(G'(\alpha)=-2\int_{c_-}^{c_+}\ell\,dz\). At a maximum this is zero, so \(\ell\) vanishes at the midpoint and
\[
\ell(c_\pm)=\pm\rho,\qquad \rho=\tfrac12\beta(c_+-c_-)\in(0,R]. \tag{1}
\]
Here \(r(c_\pm)\ge\rho\), with equality at \(c_+\) unless \(c_+=b\), and at \(c_-\) unless \(c_-=a\).

*Claim:* if \(\rho<R\) then \(c_\pm=z_\pm(\rho)\). Suppose \(w>c_+\) and \(r(w)\ge\rho\). Then \(c_+<b\), so \(r(c_+)=\rho\). As \(r(c_-)\ge\rho\) and \(r(w)\ge\rho\), concavity makes \(r\equiv\rho\) on \([c_-,w]\). A concave function constant on an interval of positive length takes its maximum there, so \(\rho=R\), a contradiction. The other end is the same.

The function \(B(\rho)=2\rho/h(\rho)\) is continuous and strictly increasing on \((0,R)\). Fix \(\rho\in(0,R)\) and take \(\beta=B(\rho)\). By (1) and the claim, a maximal hyperplane with this \(\beta\) has level \(\rho'<R\) with \(B(\rho')=\beta\), hence \(\rho'=\rho\); or level \(\rho'=R\). In the second case \(c_\pm\in[p,q]\) because \(r(c_\pm)\ge R\), so \(q>p\) and \(\beta=2R/(c_+-c_-)\ge2R/(q-p)=\lim_{\rho\uparrow R}B(\rho)>B(\rho)\), a contradiction. So the maximal hyperplane with slope \(B(\rho)\) is unique:
\[
y_1=\ell_\rho(z)=B(\rho)(z-m(\rho)),\qquad 0<\rho<R. \tag{2}
\]
By (H) it bisects the surface area.

**Step 2: the bisection equation.** \(\partial K\) consists of the graphs of \(z_\pm\) over \(\{|y|<R\}\) (these contain any flat ends), with area element \(\sigma_\pm(|y|)dy\), and the cylinder \(\{|y|=R,\ p\le z\le q\}\), up to a set of area zero. The hyperplane (2) meets the interior of \(K\), so it meets \(\partial K\) in area zero. For \(y\) uniform on the sphere of radius \(s\) in \(\mathbb R^3\), \(y_1\) is uniform on \([-s,s]\) (Archimedes). Hence the mean of \(\operatorname{sgn}(\ell-y_1)\) is \(\ell/s\) clipped to \([-1,1]\).

* If \(s<\rho\): \(z_+(s)\ge z_+(\rho)\) gives \(\ell_\rho(z_+(s))\ge\rho>s\), clipped value \(1\). Likewise \(z_-(s)\) gives \(-1\).
* If \(s\ge\rho\): \(z_\pm(s)\in[z_-(\rho),z_+(\rho)]\), so \(|\ell_\rho|\le\rho\le s\) and there is no clipping.

The bisection condition, divided by \(4\pi\), is therefore
\[
0=\int_0^\rho s^2\delta\,ds+B(\rho)\Big\{\int_\rho^R s\big[(z_+(s)-m(\rho))\sigma_++(z_-(s)-m(\rho))\sigma_-\big]ds+R\int_p^q(z-m(\rho))dz\Big\}.
\]
Put \(I(\rho)=\int_0^\rho s^2\delta\,ds\) and \(k=1/B=h/(2\rho)\), and insert \(z_\pm=m\pm h/2\). For all \(\rho\in(0,R)\),
\[
k(\rho)I(\rho)+\int_\rho^R s\Big[(m(s)-m(\rho))\Lambda+\tfrac12h\delta\Big]ds+R(q-p)(m(R)-m(\rho))=0. \tag{3}
\]
All integrals converge absolutely: \(\int_0^Rs^2\Lambda\,ds<\infty\) because the surface area is finite, and \(\Lambda\) is bounded near \(0\).

**Step 3: a cancellation.** All terms in (3) are locally Lipschitz or locally absolutely continuous on \((0,R)\). Differentiate almost everywhere and set \(U(\rho)=R(q-p)+\int_\rho^Rs\Lambda\,ds\):
\[
k'I+k\rho^2\delta-m'U-\tfrac12\rho h\delta=0 .
\]
Since \(k\rho^2=\rho h/2\), the two \(\delta\) terms cancel, leaving
\[
k'(\rho)I(\rho)=m'(\rho)U(\rho)\quad\text{for a.e. }\rho\in(0,R). \tag{4}
\]

**Step 4: Gronwall from the pole.** We have \(\delta\Lambda=\sigma_+^2-\sigma_-^2=z_+'^2-z_-'^2=2h'm'\). For \(\rho<R\), \(U(\rho)>0\). So (4) gives
\[
I'=\rho^2\delta=\frac{2\rho^2h'm'}{\Lambda}=c(\rho)I,\qquad c=\frac{2\rho^2k'h'}{\Lambda U}\quad\text{a.e.}
\]
Fix \(R_1<R\). On \((0,R_1]\): \(|h'|\le|z_+'|+|z_-'|\le\Lambda\); \(U\ge U(R_1)>0\); and \(2\rho^2|k'|=|\rho h'-h|\) is bounded, because \(h\) is bounded and \(h'\) is bounded on \((0,R_1]\) (\(h\) is concave and nonincreasing). So \(c\) is bounded on \((0,R_1]\). \(I\) is Lipschitz on \([0,R_1]\) with \(I(0)=0\), and Gronwall gives \(I\equiv0\) there. As \(R_1<R\) is arbitrary, \(I\equiv0\) on \([0,R)\), and (4) gives \(m'=0\) a.e. Since \(m\) is locally Lipschitz on \((0,R)\) and continuous on \([0,R]\), it is a constant \(m_0\). Therefore \(K=\{|y|\le R,\ |z-m_0|\le h(|y|)/2\}\), which is symmetric about \((0,m_0)\). ∎

Only directions neither parallel nor orthogonal to the axis were used.

## 2. Proof of Theorem B

Write points as \((y,z)\in\mathbb R^{d-1}\times\mathbb R\), \(K=\{|y|\le r(z)\}\). An analytic convex boundary contains no segment on a meridian at the maximum of \(r\): \(r\) would be constant on an interval, hence on \((a,b)\) by analyticity, giving a cylinder, whose boundary is not smooth. So \(r\) has a unique maximum point. Translate it to \(z=0\); near \(0\), \(r\) is analytic, \(r'(0)=0\), \(r_0=r(0)>0\).

**Claim: the Taylor series of \(r\) at \(0\) is even.** Suppose not. Let \(az^N\), \(a\ne0\), be its first odd term; \(N\ge3\) as \(r'(0)=0\). Let \(e\) be the even part of \(r\), so \(r=e+az^N+O(z^{N+2})\).

Consider the hyperplanes \(z=\tau+\theta y_1\) for small \(\theta>0\). For \(\omega\in S^{d-2}\), \(t=\omega_1\), let \(\zeta=\zeta(\omega;\tau,\theta)\) be the small root of \(\zeta=\tau+\theta t\,r(\zeta)\), the height at which the hyperplane meets \(\partial K\) in direction \(\omega\). It is smooth in \((\tau,\theta,t)\) near \((0,0,t)\). The projection of the section to \(y\)-space has radial function \(r(\zeta)\), so the section volume is \(\sqrt{1+\theta^2}\,V(\tau,\theta)\) with
\[
V=\frac1{d-1}\int_{S^{d-2}}r(\zeta)^{d-1}d\omega,\qquad
V_\tau=\int_{S^{d-2}}\frac{r(\zeta)^{d-2}r'(\zeta)}{1-\theta t\,r'(\zeta)}d\omega .
\]
The section \(z=0\) is the unique maximal section orthogonal to the axis. By (H) it bisects the surface area. By compactness every maximal hyperplane of slope \(\theta\) tends to \(z=0\) as \(\theta\to0\). So for small \(\theta\) the one given by (H) has some \(\tau=\tau(\theta)\to0\) with \(V_\tau(\tau(\theta),\theta)=0\). Comparing with \(z=0\), bisection says
\[
F(\tau(\theta),\theta)=0,\qquad F(\tau,\theta)=\int_{S^{d-2}}\int_0^{\zeta}P(z)\,dz\,d\omega,\qquad P=r^{d-2}\sqrt{1+r'^2}.
\]

*Size of \(\tau(\theta)\).* Let \(\zeta_e,P_e\) be the quantities with \(r\) replaced by \(e\). At \(\tau=0\), \(\zeta_e\) is odd in \(t\) and \(P_e\) is even, so the integral for \(e\) vanishes. Also \(P-P_e=O(z^N)\) (note \(e'(z)\cdot z^{N-1}=O(z^N)\)) and \(\zeta-\zeta_e=O(\theta^{N+1})\) at \(\tau=0\), as \(\zeta=O(\theta)\). Hence \(F(0,\theta)=O(\theta^{N+1})\). Since \(F_\tau(0,0)=|S^{d-2}|P(0)\ne0\), \(\tau(\theta)=O(\theta^{N+1})\).

*Stationarity.* At \(\tau=0\) the integral \(V_\tau\) for \(e\) vanishes by the same parity. In passing from \(e\) to \(r\), the change of \(\zeta\) contributes \(O(\theta^{N+1})\), the change of \(r^{d-2}\) and of the denominator contributes \(O(\theta^{N+1})\), and the change \(Na\zeta^{N-1}+O(\theta^{N+1})\) of \(r'\) gives the leading term. With \(\zeta=\theta tr_0+O(\theta^2)\),
\[
V_\tau(0,\theta)=Na\,r_0^{d-2}(\theta r_0)^{N-1}\int_{S^{d-2}}\omega_1^{N-1}d\omega+O(\theta^N).
\]
\(N-1\) is even, so the integral is positive. Moving from \(\tau=0\) to \(\tau(\theta)\) changes \(V_\tau\) by \(O(\theta^{N+1})\). So \(V_\tau(\tau(\theta),\theta)\ne0\) for small \(\theta>0\), a contradiction. The claim holds.

By analyticity \(r(z)=r(-z)\) near \(0\), so \(\partial K\) and \(-\partial K\) agree near the equator. Both are compact connected real-analytic hypersurfaces. The interior, relative to \(\partial K\), of \(\partial K\cap(-\partial K)\) is nonempty and open. It is closed: at a limit point both surfaces have the same tangent plane, both are analytic graphs over it, and the graphs agree on an open set accumulating at that point, hence on a whole (connected) neighbourhood. So \(\partial K=-\partial K\). ∎

The claim uses only smoothness near the equator. It does not use, and does not give, anything away from the equator when \(r\) is merely \(C^\infty\).

## 3. What was checked

`verify_revolution.py` tests, on a non-symmetric body in \(\mathbb R^4\) with a cylindrical part and a flat bottom: formula (2) against direct maximisation; the left side of (3) against a direct surface-area balance; the identity \(\frac{d}{d\rho}(\text{left side of (3)})=k'I-m'U\). It tests the leading coefficient in Theorem B for \(d=3,4,5\). Expected: agreement to all printed digits for A; ratios tending to 1 for B.

## 4. Search for a counterexample by bifurcation (numerical, not a proof)

At a centrally symmetric \(K_0\) the linearised condition on an odd perturbation \(f\) of \(\rho\) is, for \(d=3\),
\[
-\Delta Hf=a(u)\,H\sigma'(f),\qquad a=A_{tt}/F_t\ \text{at the central plane},
\]
\(H\) = integral over the hemisphere centred at \(u\), \(\sigma'\) = linearised surface density. The left operator does not depend on \(K_0\), and the right side is formally of lower order. Translations always solve it. A further kernel element would mean that the generalised eigenvalue \(\mu\) of \((-\Delta H)^{-1}aH\sigma'\) equals 1 for a non-translation mode; a sign change there would be the natural source of non-symmetric solutions far from the ball.

* Ball: \(\mu=(d-1)/(l(l+d-2))\), \(l\) odd. So \(1\) for translations, and the next is \(1/6\) for \(d=3\).
* `explore_spectrum_d3.py`, plus a random search over smooth symmetric bodies (3-dimensional, no rotational symmetry): the largest other real \(\mu\) found was about \(0.55\), at sharpened cubes and other parallelepipeds. Values for sharp bodies still rise slowly with the harmonic cut-off, so they are not converged.
* Bodies of revolution in \(\mathbb R^4\), azimuthal mode 2: the linearised equation is a three-variable linear ODE from equator to pole. The solution regular at the equator stayed positive for all profiles tried. The normalised connection coefficient is \(0.589\) for the ball and its smallest value in a random search was \(0.284\); a kernel needs \(0\).
* Nonlinear test, \(d=3\): with a random even part (not near a ball) and a random odd part of degrees 3 and 5, as large as convexity allowed, damped Newton iteration went to zero odd part in every completed run (5 runs only).

No sign of a non-symmetric solution. This is evidence, not proof; the searches are small.

## 5. Local model at an edge, and a sign that uses convexity (heuristic)

The potential \(a(u)\) blows up like \(1/|u-u_0|\) when the central plane \(u_0^\perp\) contains a pair of opposite edges of \(K_0\). This has critical (Hardy-type) scaling, so an oscillating homogeneous solution would produce infinitely many eigenvalue crossings as the edge is smoothed. For \(d=3\), a circular central section and \(\rho_s(\omega,0^+)=-\rho V(\omega)\) (\(\omega\in S^1\), \(s\) = angle to the plane), homogeneous solutions \(f=s^\lambda\varphi(\omega)\), \(s>0\), extended oddly, satisfy
\[
\lambda\int_{\omega\cdot e>0}(\omega\cdot e)^{\lambda-1}\varphi\,d\omega=\frac{2J(e^\perp)}{P(e)}\int_{\omega\cdot e>0}(\omega\cdot e)^\lambda\frac{V\varphi}{\sqrt{1+V^2}}d\omega,
\]
with \(J(\omega)=V(\omega)+V(-\omega)\ge0\) by convexity and \(P(e)=2\int_{\omega\cdot e>0}\sqrt{1+V^2}\).

*Observation: if \(J>0\) everywhere there is no solution with \(\lambda=0\).* Write \(\varphi'=\varphi(-\omega)\), etc., and \(V=\tan\alpha\), so \(J>0\) means \(\alpha+\alpha'>0\). At \(\lambda=0\) the left side is \(\varphi(e^\perp)+\varphi(-e^\perp)\). Taking \(\pm e\) shows that (right integral)/\(P\) is even, and since the two half-integrals of each quantity add up to full integrals, this ratio is a constant \(g\). So \(\varphi+\varphi'=2gJ\). If \(g=0\), differentiating the half-circle integral in \(e\) gives \((\sin\alpha+\sin\alpha')\varphi=0\), so \(\varphi=0\). If \(g\ne0\), the same differentiation determines \(\varphi=2g(V+\chi)\) with \(\chi(\sin\alpha+\sin\alpha')=\cos\alpha-\cos\alpha'\), and the constant \(g\) is consistent only if
\[
\oint\cos\alpha\,d\omega=-\oint\frac{\cos\frac{\alpha+\alpha'}2\,\sin^2\frac{\alpha-\alpha'}2}{\cos\frac{\alpha-\alpha'}2}\,d\omega .
\]
The left side is positive and the right side is \(\le0\), a contradiction.

This excludes only \(\lambda=0\), not \(\lambda=i\nu\) with \(\nu\ne0\). Numerically (`explore_edge_model.py`, winding numbers along vertical lines) the exponents that come from the singular side stay in \(\operatorname{Re}\lambda<0\), approaching 0 only in the flat limit \(V\to\infty\), and the smooth ones stay in \(\operatorname{Re}\lambda\ge0\), for all models tried. The convexity sign \(J\ge0\) is what is used. This suggests that a general proof should look for an energy-type identity on this line.

## 6. Dead ends

1. **Bifurcation from bodies of revolution, axisymmetric mode, \(d=4\).** Impossible, by Theorem A.
2. **Making \(a(u)\) large through sharp edges.** See Section 5: no supercritical case found.
3. **Cylindrical parts, where the maximal section is not unique.** The freedom of choice removes equations only for directions in which \(K\) also has no freedom (its lateral part must stay a cylinder). In \(\mathbb R^4\) the linearised system with a cylinder part is over-determined.
4. **Direct extension of Theorem A to other \(d\).** Stationarity becomes \(\int\ell\,(r^2-\ell^2)^{(d-4)/2}dz=0\). Only for \(d=4\) does this fix the two endpoints at one common level, which is what makes the equation triangular.
5. **Pointwise maximum principle for the median height.** At one direction the condition is a single scalar equation on data along the section curve and does not constrain the Hessian of the height function, except for the ball, where it gives a trace condition.

## 7. The missing step

**Unproved claim.** For a centrally symmetric convex body \(K_0\) (say smooth, \(d\ge3\)) the linearised problem of Section 4 has only the translation kernel. Even this would not finish the question: one also needs a nonlinear argument comparing \(K\) with \(-K\) without closeness, and a treatment of nonsmooth bodies. In Theorem A all three are supplied by the triangular structure of (3).

## Files

* `verify_revolution.py` — checks for Theorems A and B (numpy, scipy).
* `explore_spectrum_d3.py`, `explore_edge_model.py` — floating-point exploration for Sections 4 and 5.
