# Ou–Pan's constant \(k\)-width area question: exact odd minimizers, and the sharp even tangent law

[Ou–Pan, *Pacific J. Math.* **248** (2010), 393–401, printed p. 399, Question](https://msp.org/pjm/2010/248-2/pjm-v248-n2-p08-p.pdf#page=8) ask for the smallest area of a closed convex curve with \(w_k(\theta):=\sum_{j=0}^{k-1}h(\theta+2\pi j/k)\) equal to a specified constant \(\Lambda>0\). For every odd \(k\ge3\) the unique minimizer up to isometry is a lens formed by two radius-\(\Lambda\) disks, with area \(\Lambda^2(\pi/k-\sin(\pi/k))\). For even \(k\to\infty\), the minimum is
\[
  \left(\frac7{192}+o(1)\right)\Lambda^2(2\pi/k)^3,
\]
whereas the odd leading coefficient in the same normalization is \(1/48\). Every even near-minimizer (area equal to the minimum up to \(o(\Lambda^2 k^{-3})\)) has the same anisotropic limit, after putting a diameter along the horizontal axis and allowing vertical reflection. We give that limit in §3. The lower bound and characterization of the tangent apply in the larger class defined by the even antipodal curvature cap alone. No exact finite even optimum is used below; \(k=2\) is the classical Blaschke–Lebesgue theorem.

## 1. Curvature formulation, odd case, and an even test body

Scale to \(\Lambda=1\); write \(\ell=2\pi/k\). The planar surface-area measure in normal angle is \(h''+h\) distributionally. The sum of its \(k\) rotations is \(d\theta\), hence it has density \(\rho\in[0,1]\) and its rotations sum to 1 almost everywhere. In particular the perimeter is \(\ell\). Conversely, a nonnegative integrable density with zero first harmonics is a planar surface-area measure (unless supported on one antipodal pair); equivalently solve \(h''+h=\rho\) periodically, obtaining a support function up to translation. For such a density a constant rotation sum 1 gives \(w_k=1\), because \(w_k''+w_k=1\) and a \(2\pi/k\)-periodic function with \(k\ge2\) has no first harmonics. In the even case the antipodal cap \(\rho(\theta)+\rho(\theta+\pi)\le1\) follows. We optimize below also over this cap with prescribed perimeter \(\ell\), without imposing the rest of the rotation sum.

Since \(1-h\) is a support function (\((1-h)''+(1-h)=1-\rho\ge0\)), the body is a Minkowski summand of the unit disk, hence 1-convex: for every support point \(x\) in direction \(u\) select a support point \(y\) of the complementary summand in the same direction, so \(x+y=u\) and \(K+y\) is contained in the unit disk. [Borisenko–Drach, planar reverse isoperimetric theorem](https://www.mathnet.ru/eng/mzm9678) gives the unique radius-one lens at that perimeter as minimum among all 1-convex bodies, with area \(\pi/k-\sin(\pi/k)\). Its two antipodal normal intervals where \(\rho=1\) have length \(\pi/k\). For odd \(k\) their images modulo \(2\pi/k\) partition the orbit circle, so the lens is feasible and is the unique minimum. For even \(k\) they coincide instead, violating the cap. A minimizer exists in either class by the selection theorem modulo translations at fixed perimeter; the rotational identities or antipodal bound pass by weak convergence of surface-area measures. A limit cannot be a segment (its normal measure then has atoms) or a point (perimeter \(\ell>0\)). The same minimum is an infimum in the smooth positive-curvature class by smoothing the support function with a positive circular mollifier, which preserves the rotation sum.

For any even \(k\) put \(b=\ell/2\), \(a=\arcsin(\tfrac12\sin b)\). Use density 1 on the normal intervals
\[
 [-a,a]\ \ \text{and}\ \ \pi+\big([-b,-a]\cup[a,b]\big),
 \tag{1}
\]
and density zero elsewhere. These intervals partition the orbit circle modulo \(\ell\), as \(\pi\) is an integer multiple of \(\ell\); they satisfy \(\int e^{i\theta}\rho(\theta)d\theta=4\sin a-2\sin b=0\). The resulting body has three arcs of unit circles. The triangle of arc endpoints has base \(2\sin a\) and height \(\cos a-\cos b\), from the other two chords \(2\sin((b-a)/2)\) making angle \((a+b)/2\) with the base direction. Adding the circular cap areas gives exactly
\[
 A_*(\ell)=\sin a\,(\cos a-\cos b)+b-\tfrac12\sin(2a)-\sin(b-a)
           =b-\sin b\,\sqrt{1-\tfrac14\sin^2 b}
           \sim 7\ell^3/192.                                    \tag{2}
\]
Only the upper bound from this test is used for the tangent argument.

## 2. Thin limit and a sharp one-dimensional inequality

Take any sequence under the antipodal cap with perimeter \(\ell\downarrow0\) and area \(O(\ell^3)\); the test (1) is also feasible under that cap for arbitrary sufficiently small real \(\ell\) (use (1) with \(b=\ell/2\)). Align a Euclidean diameter of length \(D\) with the segment from \((0,0)\) to \((D,0)\). Cauchy's perimeter formula gives \(D\ge \ell/\pi\); triangles over this segment then give height from its line at most \(2A/D=O(\ell^2)\). The bounding rectangle and perimeter monotonicity now give \(2D\le\ell\le2D+O(\ell^2)\). Under \((x,y)\mapsto(x/\ell,y/\ell^2)\), pass to a Hausdorff limit \(Q\) with horizontal interval \([0,d]\), \(d=1/2\), containing the horizontal base segment. Denote its upper concave and lower convex graphs by \(U,L\), using their one-sided interior limits at the endpoints. Write \(W=U-L\). The areas of the rescaled bodies converge to \(\int_0^d W\), by area continuity.

Let \(\mu_+,\mu_-\) be the pushforwards of horizontal Lebesgue measure on \((0,d)\) under \(-U'\), \(-L'\). They have mass \(d=1/2\) and finite first moments, since the functions are bounded and convex/concave. Their combined measure is bounded by Lebesgue measure on the slope line. Indeed, for the prelimit graphs, opposite normals with common slope parameter \(s\) are \(\pm(\ell s,1)/\sqrt{1+\ell^2s^2}\). The original arclength density in normal coordinates is \(\rho\). Its projected horizontal length has multiplier \((1+\ell^2s^2)^{-1/2}\), the angle Jacobian has factor \(\ell/(1+\ell^2s^2)\), and horizontal rescaling divides by \(\ell\). Thus the cap bounds the *sum* of the two slope densities by \((1+\ell^2s^2)^{-3/2}\). The change of variable also covers corners: normal-angle intervals with \(\rho=0\) contribute no horizontal length, and the boundary normal parametrization is absolutely continuous since \(h''+h\) is bounded. On compact interior horizontal intervals the prelimit graphs converge locally uniformly and their derivatives converge at almost every point by convexity. Bounded continuous tests of the slopes therefore converge, discarding the two horizontal endpoint intervals of arbitrarily small length. The combined cap passes to the limit. No uniform integrability of the prelimit slope first moments is needed.

For a finite measure \(\mu\) with mass \(d\), set \(J(\mu)=\int_{a<b}(b-a)\,d\mu(a)d\mu(b)\). Integration of the two monotone slopes gives
\[
 |Q|=\tfrac12\big(J(\mu_+)+J(\mu_-)\big)+\tfrac d2\big(W(0)+W(d)\big).
\]
For example, the upper \(J\) equals \(\int_0^d(d-2x)U'(x)dx=2\int_0^d U-d(U(0)+U(d))\). Let \(F_\pm\) be the slope CDFs, \(t=F_++F_-\), \(D_0=F_+-F_-\). The moment difference in absolute value is \(|W(d)-W(0)|=|\int D_0(s)ds|\). Since \(W\ge0\) and \(J(\mu)=\int F(d-F)\,ds\), we get
\[
 4|Q|\ge \int\big[t(1-t)-D_0^2\big]\,ds+\left|\int D_0\,ds\right| . \tag{3}
\]
This accounts for possible vertical endpoint edges in the limiting anisotropic shape.

The combined slope cap says \(t\) is 1-Lipschitz. Also \(|D_0(s)-D_0(s')|\le |t(s)-t(s')|\), so write \(D_0(s)=f(t(s))\) for 1-Lipschitz \(f:[0,1]\to\mathbb R\), \(f(0)=f(1)=0\), \(|f(t)|\le\min(t,1-t)\). Push slope Lebesgue measure, restricted to \(0<t(s)<1\), to \(\sigma\) on \((0,1)\). It dominates Lebesgue measure \(dt\), by the monotone change of variable with \(0\le t'(s)\le1\); gaps may give atoms of \(\sigma\). Set \(\eta=\sigma-dt\). The first moments of \(\mu_\pm\) ensure that \(t(1-t)\) and \(|f|\) are \(\sigma\)-integrable.

Swap labels if necessary so \(\delta=\int_0^1 f(t)dt\ge0\). Put \(p=\int f_+,\ q=\int f_-\). On each sign component of length \(l\) the 1-Lipschitz tent has mass at most \(l^2/4\), so \(\sqrt p+\sqrt q\le1/2\). If the negative depth is \(M\), then \(q\ge M^2\) by its minimal cone, while the positive support has length at most \(1-2M\), so \(p\le(1-2M)^2/4\). Thus \(M\le1/4\). Where \(a=-f>0\), \(a\le t,1-t\), so \(t(1-t)-f^2\ge a(1-2a)\ge a/2\). With \(B=\int f_-\,d\eta\) this gives
\[
 \int[t(1-t)-f^2]d\eta+\left|\int f\,d\sigma\right|
 \ge B/2+(\delta-B)_+\ge\delta/2.                             \tag{4}
\]

For each of \(v=f_+,f_-\) with peak \(H\) and mass \(m_0\), the Lipschitz bound and two crossings of every level in \((0,H)\) give by one-dimensional coarea \(\int v(H-v)\ge 2\int_0^H y(H-y)dy=H^3/3\). Since \(H^2\le m_0\) by the minimum tent, \(\int v^2\le Hm_0-H^3/3\le(2/3)m_0^{3/2}\). Consequently, writing \(S=\sqrt p+\sqrt q\), \(Z=\sqrt p-\sqrt q\), we have
\[
 \int_0^1 f^2\le \tfrac23(p^{3/2}+q^{3/2})
 =S^3/6+SZ^2/2\le 1/48+\delta/4
\]
using \(0\le Z\le S\le1/2\) and \(SZ=p-q=\delta\). Combining (3) and (4) gives \(4|Q|\ge1/6-1/48+\delta/4\ge7/48\). With (2) this proves the sharp even asymptotic, also for the relaxed cap as \(\ell\downarrow0\).

## 3. Equality of the thin limit

At equality \(\delta=0\), the squared integral bound forces \(S=1/2,\ Z=0\), \(p=q=1/16\). Equality in the sign-component mass bound forces one positive and one negative component, each of length \(1/2\) and exactly its extremal 1-Lipschitz tent. For these tents \(t(1-t)-f^2>0\) throughout \((0,1)\); equality in (4) forces \(\eta=0\). Thus the combined slopes are uniform on an interval of length one (the inverse CDF has Lebesgue Stieltjes measure on \((0,1)\)). We have \(\int f\,d\sigma=0\), and equality in the endpoint step of (3) then forces \(W(0)=W(d)=0\). Since the body contains the base segment, both graphs vanish at both endpoints, the individual slopes have mean zero, and their combined interval is \([-1/2,1/2]\). One slope measure is Lebesgue on \([-1/4,1/4]\), the other Lebesgue on the two outer quarters. After vertical reflection if needed, the upper graph has the central slopes. Integrating their monotone quantiles gives, for \(0\le x\le1/2\),
\[
 U(x)=x/4-x^2/2,\qquad
 L(x)=
 \begin{cases}
 x^2/2-x/2,&0\le x\le1/4,\\
 x^2/2-1/8,&1/4\le x\le1/2 .
 \end{cases}
\]
These graphs yield the claimed unique tangent shape up to the allowed reflection: every subsequential limit of a rescaled near-minimizer must be an equality case of (3)–(4).
