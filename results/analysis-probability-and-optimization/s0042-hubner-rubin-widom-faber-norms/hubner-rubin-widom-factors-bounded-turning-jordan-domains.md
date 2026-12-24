# Widom factors tend to one beyond piecewise Dini smoothness: bounded total turning

Research draft, 19 December 2026.

**Theorem.** Let \(K\) be the closure of a bounded Jordan domain in \(\mathbb C\). Suppose its boundary is rectifiable and an angle of its oriented unit tangent, as a function of arclength, has bounded variation (classical bounded rotation, or finite total turning). For the optimal sup norm \(t_n(K)\) of a monic polynomial of degree \(n\),
\[
                         \lim_{n\to\infty}\frac{t_n(K)}{\operatorname{cap}(K)^n}=1 .
\]
This covers all planar convex bodies with interior and all piecewise analytic Jordan boundaries, including finite cusps. A line segment has limit \(2\) and is not in this class.

**Exact scope and primary priority.** [Miña-Díaz–Rubin–Wennman, arXiv:2509.22588, Theorem 1 and §2](https://arxiv.org/pdf/2509.22588#page=2) already proved the exact limit for piecewise Dini-smooth Jordan curves **including both types of cusps**, using tapered weighted Faber polynomials (polynomials in \(1/\Phi\) as multipliers) and Pommerenke's argument representation. This already resolves the piecewise analytic corner questions in [Hübner–Rubin, arXiv:2405.05067v3, pp. 4–5 and §4.1](https://arxiv.org/pdf/2405.05067v3#page=4) and [Rubin's 2024 thesis, p. 56, Conjecture 1 (91)](https://lucris.lub.lu.se/ws/portalfiles/portal/197481927/Avhandling_Olof_Rubin_LUCRIS-2.pdf#page=78). We credit this weighted Faber method directly. The new scope here is bounded total turning, where the corner set may be infinite or dense and the tangent angle need not have Dini modulus even at smooth points. Section 1 replaces the finite-piece Dini estimate by a variation-measure estimate and §3 tapers only the finitely many atoms over a chosen threshold; the other local turns are uniformly controlled without finite piecewise smoothness. The fixed uniform bound for Faber polynomials of bounded rotation is classical, see [Ellacott–Gutknecht (1983), §2, equations (2.3)–(2.5)](https://www.sam.math.ethz.ch/~mhg/pub/mhg-published/16-EllacottGut83-IMAJNA3p207ff.pdf#page=5); boundedness alone is weaker than the sharp limit. No claim is made for arbitrary continua or doubly exposed slit arcs.

Here is an explicit new-scope convex body: let \(f(x)=\sum_{k\ge2}2^{-k}|x-2^{-k}|\) for \(-1\le x\le1\), and take \(\{-1\le x\le1,\ f(x)\le y\le2\}\). It has a Jordan boundary and finite total turning by convexity. The lower graph has a nonzero derivative jump of size \(2^{1-k}\) at every \(x=2^{-k}\), and thus its boundary is not a finite union of Dini-smooth regular arcs: each such nonsmooth graph point would have to be an arc endpoint. This verifies a strict extension in scope, not a second proof advertised as a new solution of the prior corner or cusp result.

## 1. A local bound for the variation of the viewing angle

Consider a graph \(x+i f(x)\), with \(f\) absolutely continuous, \(f'\) of bounded variation and \(\|f'\|_\infty\le L<1\). If the observer is \(z= i(f(0)+d)\) off the graph with horizontal projection \(0\) in its interval, then its total variation of viewing angle along the graph is bounded by
\[
                 \frac{\pi+\operatorname{Var}(f')}{1-L}.                   \tag{1}
\]
Indeed, if \(x\ne0\) write \(f(x)-f(0)=x g(x)\) with \(|g|\le L\). The derivative of the angle is
\[
 \frac{d+x f'(x)-f(x)+f(0)}{x^2+(xg(x)-d)^2},
 \qquad x^2+(xg(x)-d)^2\ge(1-L)(x^2+d^2).
\]
The term \(|d|/(x^2+d^2)\) has integral at most \(\pi\), interpreted as zero when \(d=0\) and the graph portion omits the origin. For \(x>0\), the absolute value of the remaining numerator is at most \(\int_{(0,x]} u\,d|Df'|(u)\), by integrating \(f'(x)-f'(v)\) first in \(v\in(0,x)\). Divide by \(x^2\) and integrate in \(x\); Fubini gives a bound of \(\operatorname{Var}_{x>0}(f')\), since \(u\int_u^\infty x^{-2}\,dx=1\). Apply the reflected argument on the negative side. This proves (1), with a possible jump of \(f'\) at zero harmless. If the projection is outside the graph interval, extend \(f\) by the two endpoint tangent lines, using the one-sided limits of \(f'\). This does not increase \(L\) or \(\operatorname{Var}(f')\); the bound on the original portion follows by the same calculation with the horizontal projection as origin. When the extension itself happens to pass through the observer, the calculation on the original portion still bounds its absolutely continuous angular variation.

A finite-turning boundary \(\Gamma=\partial K\) can be divided into finitely many closed arcs on whose open interiors the tangent angle has variation less than any specified positive constant. Use the cumulative variation measure to partition, putting every large jump at an endpoint. After rotating axes, each small-turn arc is the graph of a Lipschitz function with \(\|f'\|_\infty<1/2\): its horizontal coordinate is strictly increasing with speed uniformly bounded below. Moreover \(f'=\tan\alpha\) relative to this coordinate, so its variation is at most a fixed multiple of the tangent-angle variation. Applying (1) on the finitely many arcs gives a global \(C_\Gamma<\infty\) such that
\[
                      \int_\Gamma |d\arg(\zeta-z)|\le C_\Gamma
                         \qquad(z\in\operatorname{int}K).                 \tag{2}
\]
In particular a single graph arc whose tangent angle has variation at most \(2\epsilon\) has angular variation at most \(\pi+C\epsilon\) for any such observer, with an absolute \(C\) when \(\epsilon\) is small. This sharper local bound, not just (2), is used below.

## 2. The exact Faber formula and a uniform oscillatory estimate

Write \(c=\operatorname{cap}(K)>0\), and use the normalized inverse exterior map \(\Psi(w)=c w+a_0+O(1/w)\), with inverse \(\Phi\). The circle trace \(\rho(t)=\Psi(e^{it})\) is a counterclockwise homeomorphism onto \(\Gamma\), by the Jordan boundary extension theorem. It is of bounded variation because \(\Gamma\) is rectifiable, and it is absolutely continuous: subtracting the first term \(c e^{it}\), the finite complex derivative measure has only nonpositive Fourier frequencies, so the F. and M. Riesz theorem applies (with conjugation if using the opposite sign convention). In particular \(\rho'\in L^1\). This is also the usual absolute-continuity theorem for the circle correspondence of a rectifiable Jordan boundary.

Let \(F_m\) be the polynomial part of \(\Phi^m\) at infinity, so its leading coefficient is \(c^{-m}\). For \(z\) in the interior, Cauchy's formula on \(\Psi(|w|=r)\), \(r>1\), gives
\[
 F_m(z)=\frac{r^m}{2\pi i}\int_0^{2\pi} e^{imt}\,
                           d_t\log(\Psi(re^{it})-z)
       =\frac{r^m}{\pi}\int_0^{2\pi} e^{imt}\,
                           d_t\arg(\Psi(re^{it})-z),\qquad m\ge1.          \tag{3}
\]
For the second equality, \((\Psi(w)-z)/(c w)\) is nonzero on the exterior disk including infinity, with value 1 at infinity. Its holomorphic logarithm there has only strictly negative powers. Thus the derivative of \(\log(\Psi(re^{it})-z)\) has only nonpositive Fourier frequencies, so its conjugate contributes zero against \(e^{imt}\) for \(m\ge1\). The formula with \(r=1\) follows as \(r\downarrow1\). The radial traces converge uniformly and their derivative measures converge weakly with bounded total variation: \(\Psi(re^{it})-c r e^{it}\) is the Poisson extension of \(\rho(t)-c e^{it}\) at inverse radius \(r^{-1}\), which does not increase variation. For fixed interior \(z\) the denominator in the logarithmic derivative stays bounded away from zero. This proves (3) at the boundary contour without a corner value convention.

For a polynomial \(p(w)=\sum_{j=0}^d p_jw^j\) with \(p_0=1\), put \(G_n=\sum_{j=0}^d p_jF_{n-j}\) for \(n>d\). Thus \(c^n G_n\) is monic and
\[
 G_n(z)=\frac1\pi\int_0^{2\pi} e^{int}p(e^{-it})
                            \operatorname{Im}\frac{\rho'(t)}{\rho(t)-z}\,dt
                    \qquad(z\in\operatorname{int}K).                       \tag{4}
\]
Use an arclength parameter \(s\) on the boundary circle of perimeter \(P\), write its position as \(\gamma(s)\), and let \(s(t)\) give the arclength position of \(\rho(t)\). For every fixed \(0<r_0<P/2\), the part of (4) with circular arclength distance \(\operatorname{dist}(s(t),s_0)\ge r_0\) has a limit as the interior \(z\to\gamma(s_0)\), and that limiting integral tends to zero as \(n\to\infty\), uniformly in \(s_0\). Indeed on this part \(|\rho(t)-\gamma(s_0)|\) has a positive uniform lower bound by compactness and injectivity of the Jordan parametrization. The limiting nonoscillating amplitudes
\[
 t\mapsto
  \mathbf1_{\{\operatorname{dist}(s(t),s_0)\ge r_0\}}\,
            p(e^{-it})\,\operatorname{Im}
                  \frac{\rho'(t)}{\rho(t)-\gamma(s_0)}
\]
form a compact subset of \(L^1(dt)\): dependence on \(s_0\) is continuous by dominated convergence, because cutoff endpoints correspond to at most two values of \(t\), and \(|\rho'|\) is integrable. The Riemann–Lebesgue lemma is uniform on that compact set, by a finite \(L^1\) net. This uses no analytic extension of \(\Phi\) through corners.

## 3. Tapering the large turns and proving the sharp limit

Fix \(0<\epsilon<1/100\). On the arclength circle let \(\mu\) be the finite variation measure of the tangent angle; include the cut of a chosen angle lift among the exceptional points. Choose the finite set of points whose \(\mu\)-atoms exceed \(\epsilon\), together with that cut. If these correspond to phases \(t_1,\ldots,t_k\) under \(\rho\), choose a polynomial \(p\) with \(p(0)=1\), \(\|p\|_{\overline{\mathbb D}}\le1+\epsilon\), and \(p(e^{-it_j})=0\) for every \(j\). To do so start from
\[
 p_\lambda(w)=\prod_{j=1}^k
              \frac{1-e^{it_j}w}{1-\lambda e^{it_j}w},\qquad \lambda<1.
\]
Each factor has sup norm at most \(2/(1+\lambda)\) and constant 1. Choose \(\lambda\) near 1, and approximate the analytic reciprocal of the denominator product uniformly on the disk by a Taylor polynomial, preserving its constant 1 and retaining the common numerator. If the set is empty simply take \(p=1\).

By continuity, choose open arclength neighborhoods \(U_j\) of the exceptional points on which \(|p(e^{-it})|\le\epsilon\). Choose smaller open neighborhoods \(V_j\) with closures contained in \(U_j\). There is \(r_0>0\) such that every circular \(r_0\)-neighborhood centered at \(s_0\in\bigcup V_j\) is contained in some \(U_j\) (use a uniform Lebesgue number for this finite cover of the union of the smaller closures). Also arrange that for \(s_0\notin\bigcup V_j\), its circular \(r_0\)-neighborhood has tangent-angle variation at most \(2\epsilon\). Otherwise shrinking radii and compactness would give a limit center outside these neighborhoods with a variation atom at least \(2\epsilon\), contrary to its selection. The intervals in this latter case avoid the angle-lift cut. All choices of \(p,U_j,V_j,r_0\) are fixed before \(n\) increases.

For the boundary point \(\gamma(s_0)\), split (4) into the local arc of circular arclength radius \(r_0\) and its complement, and take any sequence of interior \(z\) tending to that point. On the complement the limit is \(o(1)\) uniformly in \(s_0\) by §2. If \(s_0\in\bigcup V_j\), on the local arc the multiplier is at most \(\epsilon\), so its contribution has modulus at most \(\epsilon C_\Gamma/\pi\) by (2). Otherwise the local arc is a graph of tangent-angle variation at most \(2\epsilon\), and (1) bounds its contribution by \((1+\epsilon)(\pi+C\epsilon)/\pi\), uniformly up to the boundary. Since \(G_n\) is a polynomial, continuity then gives
\[
            \limsup_{n\to\infty}\|G_n\|_\Gamma
               \le \max\{\epsilon C_\Gamma/\pi,\ (1+\epsilon)(1+C\epsilon/\pi)\}.
\]
The maximum-modulus principle extends this to \(K\). The polynomials \(c^n G_n\) are monic, and \(\epsilon\downarrow0\) gives the upper limit 1. The lower bound is the classical Szegő inequality (also immediate by applying the maximum principle in the exterior to \(T_n(z)/(c\Phi(z))^n\), whose value at infinity is 1). This proves the theorem.

For comparison with the prior scope: any finite piecewise-analytic Jordan boundary has finite total turning, since on an analytic piece the derivative has analytic direction after factoring its finitely many finite-order zeros, and the finitely many one-sided joining angles contribute finite jumps. Convex bodies with interior have total turning \(2\pi\). For the actual extremal monic polynomials a standard normal-family consequence is \(T_n(z)/(c\Phi(z))^n\to1\) locally uniformly in the exterior including infinity: the functions are bounded by their Widom factors and take the value 1 at infinity, so every limit is the constant 1. This note does not assert eventual monotonicity in \(n\), and no asymptotic rate is claimed.