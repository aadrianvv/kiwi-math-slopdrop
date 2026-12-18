# Both Belloni–Horstmann–Kawohl conjectures on the minimal-area cone fail

**Scope.** [Belloni–Horstmann–Kawohl, *Cones based on reflection symmetric convex polygons*, Forum Math. 19 (2007), 933–953](https://doi.org/10.1515/FORUM.2007.036), [author PDF](https://www.mi.uni-koeln.de/mi/Forschung/Kawohl/kawohl/Pleijel.pdf#page=16), §4.3 Conjecture 1 asserts that if the planar convex base has more than one largest-inscribed-circle center, then the minimizing projected apex always belongs to their set. A four-vertex trapezoid disproves this at **every** positive height. Their Conjecture 2 asserts sufficiency of support-function condition (3) for height independence. An analytic strictly positively curved body obeys (3), and in fact both individual endpoint moment conditions from which (3) was formed, but has a nonconstant optimal projected apex. The two limiting apex projections in this example are exactly the same point. In §4 we give the full test replacing (3). The original Pleijel 1955 problem, [Croft–Falconer–Guy A31](https://doi.org/10.1007/978-1-4612-0963-8), asks among other things for the limiting positions; we are not claiming these previously known limit characterizations as novel. B. N. Cheng, *On a problem of A. Pleijel*, Geom. Dedicata 44 (1992), 139–145, predates and is explicitly credited by the 2007 article for the smooth endpoint formulas; the two conjectures treated here are the 2007 §4.3 additions. Targeted searches for the paper’s title, CMIC conjecture, and (3) found no exact counterexamples; formal priority remains provisional.

## 1. Surface area and stationarity

Let \(K\subset\mathbb R^2\) be a convex body; \(n\) is its exterior normal defined arclength-a.e. on \(\partial K\). For \(x\in K\), write \(d_x=(q-x)\cdot n(q)\ge0\) at a point \(q\in\partial K\). The surface-area objective, up to the constant base area, is
\[
 L_h(x)=\tfrac12\int_{\partial K}\sqrt{h^2+d_x^2}\,ds,\qquad h>0.       \tag{1}
\]
For example, parametrize the lateral surface by
\(((1-t)x+t\gamma(s),h(1-t))\) with \(\gamma\) an arclength parametrization and \(0<t<1\); at each height this is injective up to closure of the boundary parameter, and its area Jacobian is \(t\sqrt{h^2+d_x^2}\). This also gives the sum-of-triangles formula for polygons. The integrand is strictly convex in its scalar distance. The normals are not all supported on any line (a bounded body with interior has positive projected length in every direction), so \(L_h\) is strictly convex, continuous on compact \(K\), with a unique minimizer \(x_h\). Its stationarity condition at an interior point is
\[
     \int_{\partial K}w_h(d_x)n\,ds=0,\qquad
             w_h(t)=t/\sqrt{h^2+t^2}.                              \tag{2}
\]

## 2. An exact trapezoid refuting Conjecture 1

For real \(a,b\) distinct, and \(D>\sqrt{1+a^2}+\sqrt{1+b^2}\), take
\[
       K=\{(X,Y):-1\le Y\le1,\ aY\le X\le D+bY\}.
\]
The four vertices are distinct and both horizontal edges have positive length, since \(D>|a-b|\). The largest inscribed disk has radius \(1\): the horizontal strip gives this upper bound, attained precisely by the centers
\[
       Y=0,\qquad \sqrt{1+a^2}\le X\le D-\sqrt{1+b^2}.
\]
Indeed inequalities for containing a disk in the four supporting halfplanes are exactly the four distance bounds. This is a positive-length segment of **interior points** of \(K\). A literal example is \(a=1,b=0,D=4\).

At any point on this segment, the supporting-line distances to the left and right sides are \(d_L=X/\sqrt{1+a^2}\) and \(d_R=(D-X)/\sqrt{1+b^2}\); both horizontal sides have distance \(1\). An edge contributes its length times its outward normal to the vector measure in (2). The left and right vectors are \(2(-1,a)\) and \(2(1,-b)\), and the upper and lower vectors are \((0,D+b-a)\) and \((0,-(D-b+a))\). Thus the first component of (2) could vanish only when \(w_h(d_L)=w_h(d_R)\), i.e.
\[
       d_L=d_R=s=\frac{D}{\sqrt{1+a^2}+\sqrt{1+b^2}}>1,
\]
by strict monotonicity of \(w_h\). At that point the second component is \(2(b-a)(w_h(1)-w_h(s))\ne0\). Consequently no point of the entire incenters’ segment is stationary, hence no such point is the minimizing projected apex, for **any** \(h>0\).

## 3. Analytic counterexample to Conjecture 2 even with both endpoint balances

Put \(c_j(\theta)=\cos(j\theta)\), \(f_w=c_2+c_3+w c_4\), and take \(\varepsilon\) small and \(w\) near \(-1\). For all integrals in this section use \(0\le\theta\le2\pi\).
Define
\[
 \begin{split}
 \rho&=1+\varepsilon(f_w+f_w''),\\
 T&=\frac{\int \rho(1+\varepsilon f_w)c_1\,d\theta}
          {\int \rho c_1^2\,d\theta},\\
 \lambda&=1+\varepsilon f_w-Tc_1,\qquad p=\lambda-1 .
 \end{split}                                                       \tag{3}
\]
The denominator is positive and \(T=O(\varepsilon^2)\) uniformly for \(w\) near \(-1\), since no \(c_1\) occurs in \(f_w\) or \(f_w+f_w''\). Both \(\lambda\) and \(\rho=\lambda+\lambda''\) are strictly positive. Hence \(\lambda\) is the support function of an analytic strictly convex base of positive curvature, with the origin interior and arclength element \(\rho\,d\theta\) at normal \((\cos\theta,\sin\theta)\). Directly, the standard inverse normal parametrization \(q=\lambda n+\lambda'n^\perp\) has \(q'=\rho n^\perp\); its projection on any fixed unit normal is maximized at that normal parameter, which verifies the claimed support. All the sine moments below vanish by reflection. Also
\(\int\rho c_1=0\) and \(\int\rho\lambda c_1=0\) by construction, so \(\int \rho p c_1=0\).

We now impose the other endpoint moment. The function
\[
 B(\varepsilon,w)=\varepsilon^{-2}\int\rho\lambda^{-2}c_1\,d\theta
\]
extends real-analytically to \(\varepsilon=0\): the power series for \((1+p)^{-2}\) converges uniformly near these parameters, and the constant and linear terms integrate to zero exactly. At \(\varepsilon=0\) it is \(3\int f_w^2c_1=3\pi(1+w)\), since the adjacent cosine pairs \(2,3\) and \(3,4\) are exactly the terms giving frequency 1. Its \(w\)-derivative is nonzero. The analytic implicit-function theorem therefore gives \(w=w(\varepsilon)=-1+O(\varepsilon)\) with \(B(\varepsilon,w(\varepsilon))=0\). Choose sufficiently small nonzero positive \(\varepsilon\). Our body obeys
\[
        \int\rho\lambda u\,d\theta=
        \int\rho\lambda^{-2}u\,d\theta=0,\qquad
        u=(\cos\theta,\sin\theta).                                  \tag{4}
\]
In particular \(\rho(\lambda^{-2}-\lambda)\) has no first harmonics, which is exactly the required Fourier form of (3) in the BHK article (its support \(\lambda\) uses the origin we chose). This is stronger than their equality of the first harmonics.

These identities do not kill the next large-height moment. Set \(I_j=\int\rho p^j c_1\). Here \(I_0=I_1=0\), and \(\int\rho\lambda^{-2}c_1=3I_2-4I_3+O(\varepsilon^4)=0\). Consequently
\[
 \int\rho\lambda^3c_1=3I_2+I_3
   =5I_3+O(\varepsilon^4)
   =-\frac{15\pi}{4}\varepsilon^3+O(\varepsilon^4)\ne0.               \tag{5}
\]
For the last equality the coefficient of \(c_1\) in \((c_2+c_3-c_4)^3\) is \(-3/4\): the \(3c_2^2c_3\) term contributes \(3/4\), the \(-6c_2c_3c_4\) term contributes \(-3/2\), and all remaining triple products give zero. The errors from \(w+1\), \(\rho-1\) and \(T\) in \(I_3\) are \(O(\varepsilon^4)\). The \(x\)-component of (2) at \(x=0\) is therefore
\[
  h^{-1}\int\rho\lambda c_1-\tfrac12 h^{-3}\int\rho\lambda^3c_1+O(h^{-5})
     \ne 0
\]
for sufficiently large finite \(h\), holding this body fixed. Thus \(0\) is not the minimizer at those heights.

Here both endpoint apices really do project to \(0\). The large-height rescaled objectives converge uniformly on \(K\), after subtracting constants, to a positive multiple of \(\int d_x^2 ds\); its strictly convex quadratic has unique minimizer \(0\) by (4). For the small-height limit, \(\int d_x ds=2|K|\) is fixed by the divergence theorem, so
\[
    2h^{-2}(L_h(x)-|K|)
           =\int_{\partial K}\frac{1}{\sqrt{h^2+d_x^2}+d_x}\,ds.      \tag{6}
\]
For each interior \(x\) this converges to \(\frac12\int d_x^{-1}ds\). The liminf along every \(x_h\to x\) is at least the same extended integral by Fatou. The integral diverges at each boundary point \(x\): along arclength from \(x\), \(0\le d_x\le\|\gamma(s)-x\|\le s\). The strictly convex interior limiting functional has stationary point \(0\) by the inverse-square condition in (4), and hence its unique minimum there. Comparing (6) at \(x_h\) and \(0\), every subsequential small-height limit is \(0\). Since the large-height limiting optimum is \(0\) while no sufficiently large finite-height optimum is \(0\), the projected apex is not constant. This proves the claimed smooth false instance of Conjecture 2.

## 4. What all heights actually require

For an interior \(x\), height independence at \(x\) is equivalent to the vector-valued pushforward
\[
       (d_x)_*(n\,ds)=0                                              \tag{7}
\]
as a measure on positive support distances. Sufficiency follows immediately from (2). For necessity, (2) at every large \(h\) and the convergent power series in \(h^{-2}\) give \(\int d_x^{2j+1}n\,ds=0\) for all \(j\ge0\). With \(\min d_x>0\), the functions \(t\,P(t^2)\) for polynomials \(P\) are dense in the continuous functions of \(t\) on the compact distance interval, by applying polynomial approximation to \(g(\sqrt s)/\sqrt s\). Thus (7) follows. If a fixed common optimum at all heights exists it is interior: the same liminf argument (6), with comparison to any interior point, excludes a boundary limit. For polygons, (7) has the simple exact form that for **each** distinct support-line distance, the sum of length-weighted outward normals of edges at that distance must be zero. This criterion is elementary from the full stationarity family; the decisive distinction from the conjecture is that the two endpoint moments can vanish without the whole measure vanishing, as (3)–(5) demonstrate.
