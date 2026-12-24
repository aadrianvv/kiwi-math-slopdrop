# The missing Blaschke boundary at the disk is tangent to the thin-cylinder curve, and is not parabolic

Let \(x=4\pi S/M^2,\ y=48\pi^2 V/M^3\) and \(Y_-(x)=\min\{y(K):x(K)=x\}\), for compact convex bodies in \(\mathbb R^3\) in the normalization of [Blaschke (1916)](https://eudml.org/doc/145477) and [Croft–Falconer–Guy A21, pp. 33–34](https://dokumen.pub/unsolved-problems-in-geometry-unsolved-problems-in-intuitive-mathematics-1nbsped-9781461269625-9781461209638.html). Put \(a=8/\pi^2\), the coordinate of the flat unit disk. Then
\[
                        Y_-(a+\varepsilon)
                           =\left(\frac{6}{\pi-2}+o(1)\right)\varepsilon
                       \qquad(\varepsilon\downarrow0).                   \tag{1}
\]
The bound is all-body and requires no regularity. Together with [the spherical endpoint tangent](blaschke-intrinsic-volume-diagram-sharp-spherical-tangent.md), it gives both slopes of the missing boundary. Moreover **no parabola, including a rotated parabola, is the missing lower boundary.** This answers the subsidiary parabolic-shape question of A21, not the full determination of \(Y_-\).

Classical cylinder data give the example in (1), e.g. [Saorín, Example 1.3, p. 25](https://webs.um.es/beca/Investigacion/SaorinGomez.pdf#page=51); they do not give the requisite lower bound for all bodies. The sliced-sphere family used below likewise goes back to Hadwiger and [Bieri](https://doi.org/10.1007/BF02038462). The universal bound and parabolic obstruction are the new claims. The older Groemer parabola is a much weaker lower bound at this endpoint (its slope there is \(1/\pi\)); the tests by [Ogleznev–Ponomarev](https://sci.ru/articles/22889) concern selected bodies of revolution. The parabola considered in [Sangwine–Yager (1989)](https://doi.org/10.2307/2325209) is not being refuted here as a *lower bound*: the assertion addressed in A21 is whether some parabola is the *exact boundary*.

## 1. A tilted-projection inequality

Put \(K\) in the slab \(0\le z\le H\), with bounded horizontal diameter. For \(w\in S^1\) and \(t\in\mathbb R\) write \(h(w,t)=\max_{(x,z)\in K}(w\cdot x+tz)\). Let \(P\) be its horizontal projection, \(p\) the perimeter of \(P\), \(M_0=\pi p/2\), and
\[
             g(t)=\tfrac12\int_{S^1}\big[h(w,t)+h(w,-t)-2h(w,0)\big]\,dw
             \qquad(t\ge0).
\]
Here \(dw\) is angle measure of mass \(2\pi\). This function is even upon extension to the line, convex, nonnegative, and \(g(0)=0\). Since all vertical coordinates are in \([0,H]\), for any \(\Delta>0\) the support increment from \(t\) to \(t+\Delta\) belongs to \([0,H\Delta]\), and the opposite increment to \([-H\Delta,0]\). Thus \(g\) is \(\pi H\)-Lipschitz. Integrating the support over \(S^2\) by vertical slope gives
\[
             M-M_0=2\int_0^\infty \frac{g(t)}{(1+t^2)^2}\,dt .              \tag{2}
\]
Indeed the homogeneous support contributes \((1+t^2)^{-1/2}\) and the sphere element \((1+t^2)^{-3/2}dt\,dw\), with signed slope \(t\).

For \(e\in S^1\), \(s\ge0\), consider the planar image \(P_{s,e}=\{x+sz e:(x,z)\in K\}\) and its perimeter \(p_{s,e}\). The Euclidean projection onto \((-s e,1)^\perp\) has area \((1+s^2)^{-1/2}|P_{s,e}|\): projection along the normal onto the horizontal plane gives \(P_{s,e}\), and orthogonal projection from the horizontal plane back multiplies area by the absolute vertical normal component. The sphere element on either hemisphere in this parametrization is \(s(1+s^2)^{-3/2}\,ds\,de\). By Cauchy's projection formula
\[
          S=\frac{2}{\pi}\int_0^\infty\frac{s}{(1+s^2)^2}
                            \int_{S^1}|P_{s,e}|\,de\,ds .                 \tag{3}
\]
On \(s\le H^{-1}\) use the planar isoperimetric bound \(|P_{s,e}|\le p_{s,e}^2/(4\pi)\), expanding that square around \(p\). We have \(|p_{s,e}-p|\le 2\pi Hs\) by integrating support functions, so the integrated quadratic term is \(O(H^2\log(2/H))\). On \(s>H^{-1}\), \(P_{s,e}\subset P+[0,Hs]e\) gives \(|P_{s,e}|\le C(1+Hs)\) by a bounding rectangle in axes \(e,e^\perp\). Its contribution is \(O(H^2)\), as are the tails of the constant and linear terms when extended back to infinity. These estimates are uniform for bounded horizontal diameter.

For the linear term in (3), the perimeter support integral gives
\(\int_{S^1}(p_{s,e}-p)\,de=\int_0^{2\pi}g(s|\cos\varphi|)\,d\varphi\).
Use coordinates \((t,r)=(s\cos\varphi,s\sin\varphi)\) and integrate \(r\) using \(\int_\mathbb R (1+t^2+r^2)^{-2}dr=\pi/[2(1+t^2)^{3/2}]\). The constant term in (3) is \(p^2/(2\pi)\). Consequently
\[
             S\le \frac{p^2}{2\pi}
                  +\frac p\pi\int_0^\infty\frac{g(t)}{(1+t^2)^{3/2}}\,dt
                  +O(H^2\log(2/H)).
\]
Since \(p^2/(2\pi)=a M_0^2/(4\pi)\), (2) now gives
\[
     S-a M^2/(4\pi)
         \le \frac p\pi\int_0^\infty g(t)k(t)\,dt+O(H^2\log(2/H)),
     \quad k(t)=(1+t^2)^{-3/2}-\frac4\pi(1+t^2)^{-2}.                    \tag{4}
\]
The omitted quadratic contribution \(-a(M-M_0)^2/(4\pi)\) is nonpositive.

## 2. Limit at the flat disk

Consider any sequence with \(x(K)\downarrow a\), \(x(K)>a\), and \(y(K)\to0\); it suffices to bound the ratio along such sequences, since a smaller limiting \(y/(x-a)\) would force \(y\to0\). Fix \(M=\pi^2\) and remove translations. This family is Hausdorff compact by the mean-width diameter bound. Every limit along this sequence is a flat unit disk: its volume is zero and \(x=a>0\) requires dimension two; a planar body has \(S=2|P|\), \(M=\pi p(P)/2\), and equality in the planar isoperimetric inequality is then forced. After subsequence and rotation, the disk is horizontal. Choose the vertical axis of each \(K\) along a minimum-width direction and translate to \(0\le z\le H\), where \(H\) is this minimum width. The directions converge up to sign to the limiting disk normal by uniform width convergence. Thus \(H\to0\), the horizontal projections tend to the unit disk \(D\), and \(p\to2\pi\). Also \(V\ge cH\): choose vertices of a fixed nondegenerate disk triangle as limits of triples of points of \(K\); the plane of each triangle has a point of \(K\) at distance at least \(H/2\), giving a tetrahedron of volume at least \(cH\).

The blown-up bodies \(L_H=\{(x,z/H):(x,z)\in K\}\) are compactly confined, and along a further subsequence they converge to a convex body \(L\subset\mathbb R^2\times[0,1]\) projecting onto \(D\), with \(V(L)=\lim V(K)/H\ge c\). For \(x\in D\) write \(w_L(x)\) for the length of the vertical fiber of \(L\) at \(x\), including length zero for a singleton. The fiber exists by compactness, including at the rim. Its length is a nonnegative concave function, since the Minkowski interpolation of two vertical fiber intervals lies in the fiber over the interpolated point. Define
\[
             W_L=\tfrac12\int_{S^1}w_L(e)\,de\le \int_D w_L(x)\,dx
                           =V(L).                                      \tag{5}
\]
Indeed, \(w_L(0)\) is at least the mean rim width by the midpoint inequality on opposite pairs. The radial interpolation inequality then gives at least that mean for the mean on every inner circle. Integrate with radial weight \(r\,dr\).

The functions \(g/H\) are equi-Lipschitz with common bound \(\pi t\), so select a locally uniform limit \(G\). For each fixed \(w\in S^1\), \(t\ge0\), choose maximizers in \(L_H\) for the two support terms with slope \(\pm Ht\); their horizontal scalar values are within \(Ht\) of \(h(w,0)\) since all scaled heights \(Z^\pm_H\) lie in \([0,1]\). Their horizontal coordinates therefore converge to the unique disk support point \(w\). The normalized paired increment is at most \(t(Z_H^+-Z_H^-)\), and every limit of either maximizing point lies over \(w\) in \(L\). The limsup is consequently at most \(t w_L(w)\), without any continuity of the rim fibers. The increments are nonnegative and bounded by \(t\); reverse Fatou gives \(G(t)\le W_L t\). Also \(\int (g/H) k\to\int Gk\) by domination with \(\pi t|k(t)|\).

For the signed kernel in (4), \(\int_0^\infty k=0\) and \(k\) changes sign exactly once, from negative to positive. Thus \(\int_s^\infty k\ge0\) for every \(s\ge0\). The hinge functional \(J(s)=\int_s^\infty(t-s)k(t)\,dt\) is nonincreasing, and \(J(0)=1-2/\pi\). Every convex nonnegative \(G\) with \(G(0)=0,\ G(t)\le W_L t\) is a nonnegative mixture of the linear hinge \(t\) and the hinges \((t-s)_+\), of total coefficient at most \(W_L\): use the right derivative at zero and the distributional second derivative on \(s>0\), whose total plus that derivative is the asymptotic slope. Signed Fubini is valid because \(t|k(t)|\) is integrable. Therefore
\[
                    \int_0^\infty G(t)k(t)\,dt
                         \le (1-2/\pi)W_L .
\]
Equations (4) and (5) yield
\[
 \limsup \frac{x-a}{y}
 = \limsup\frac{M}{12\pi V}\big(S-a M^2/(4\pi)\big)
 \le \frac{\pi-2}{6}\frac{W_L}{V(L)}
 \le \frac{\pi-2}{6}.
\]
The subsequences can be taken from any sequence approaching a violation, proving the uniform endpoint lower bound. Conversely the unit-radius cylinder of height \(H\) has \(S=2\pi(1+H)\), \(V=\pi H\), \(M=\pi^2+\pi H\). Its \(x\) increases from \(a\) at rate \(x'(0)=8(\pi-2)/\pi^3\), while \(y'(0)=48/\pi^3\). Their ratio is \(6/(\pi-2)\), proving (1).

## 3. No parabola can be the missing boundary

Write \(d=1-a\), \(b_0=6/(\pi-2)\), \(b_1=6\). A parabolic arc joining \(A=(a,0)\), \(B=(1,1)\) admits a regular quadratic parametrization between them, hence is the quadratic Bézier curve with control point \(Q\) at the intersection of its two endpoint tangent lines. This holds for any orientation of the parabola. The two proved slopes force \(1-Q_x=v=(1-b_0 d)/(b_1-b_0)>0\). At parameter \(1-\tau\), its horizontal deficit is \(\delta=2v\tau+(d-2v)\tau^2\), and its height above the ball tangent \(1-6\delta\) is \((6d-1)\tau^2\). Its second-order coefficient is therefore
\[
                         \frac{6d-1}{4v^2}>200 .
\]
For explicit bounds, \(3.141<\pi<3.142\) gives \(0.189<d<0.190,\ 5.25<b_0<5.26\), so \(b_0 d<1\), \(v<0.011\), and \(6d-1>0.134\).

Such a coefficient contradicts a sequence of the sliced balls in the spherical companion. For each large \(m\), take \(m\) directions separated by at least \(2/\sqrt m\) (a maximal such set covers the sphere by caps of area \(<4\pi/m\)). Remove the \(m\) caps of height \(t=1/(4m)\); their closed normal caps are disjoint since \(\arccos(1-t)<2\sqrt t\). Put \(D_2=mt^2,\ D_3=mt^3=4D_2^2\). The exact single-cap formulas, added across the disjoint cuts, give
\[
 \frac{S}{4\pi}=1-D_2/4,\qquad
 \frac{3V}{4\pi}=1-3D_2/4+D_3/4,\qquad
 \frac{M}{4\pi}=1-D_2/12-D_3/60+o(D_2^2).
\]
The coefficient \(1/60\) is from \(\alpha\sin\alpha/2=t-t^2/6-t^3/30+O(t^4)\), \(\alpha=\arccos(1-t)\). Expanding the normalized ratios gives \(1-x\sim D_2/12\) and \(y-(6x-5)=D_3/10-D_2^2/48+o(D_2^2)\). Hence along this sequence \(Y_-(1-\delta)\le1-6\delta+(273/5+o(1))\delta^2\), strictly below the sole parabolic candidate. No claim is made about the exact quadratic coefficient of the true boundary.
