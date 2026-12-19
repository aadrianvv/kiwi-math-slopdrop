# Equichordal planar shadows force a ball, without regularity assumptions

**Theorem.** Suppose \(K\subset\mathbb R^d\), \(d\ge3\), is a convex body and \(p\in\operatorname{int}K\). In each two-dimensional orthogonal projection suppose all chords through the image of this **same** \(p\) have the same length, which is allowed to depend on the plane. Then \(K\) is a Euclidean ball with center \(p\).

This is exactly [Aguilar–Arteaga, Ayala–Figueroa, Jerónimo–Castro and Morales–Amaya, Conjecture 4](https://arxiv.org/pdf/2308.02956v2#page=10) in dimension three, posed in [their first version in 2023](https://arxiv.org/abs/2308.02956v1) and retained in February 2026. Their Theorem 7 additionally assumes strict convexity and that \(p\) is equichordal in \(K\) itself, and concludes revolution. Their Remark 3 concerns the easier case of the same chord length in every projection. Neither assumption is made here; the center is fixed across all planes, not independently chosen. The previous \(C^2\)-support argument in this project supplies the final scalar Taylor contradiction, reproduced below. The new ingredient is that an arbitrary hypothetical counterexample has an axially symmetric equatorial belt, obtained from its levels by elementary ancient parabolic comparison.

We work in dimension three with \(p=0\). The general case follows by applying the theorem to every three-dimensional shadow: the support of a plane shadow is the restriction of the original support to that plane, and iterated orthogonal projection onto nested spaces is direct projection. Write \(h\) for the spherical support, \(\tilde h\) for the homogeneous support, and \(c(n)\) for the common radial chord length in the plane \(n^\perp\).

## 1. Diameter normalization and local support relations

Let \(2R\) be the diameter, attained by \(x,y\), and set \(u=(x-y)/|x-y|\). Both are extremal support points in their respective directions \(u,-u\) (otherwise a longer difference has \(u\)-component greater than \(2R\)). If \(x,y\) are not collinear with \(0\), choose \(n_0\) in their span perpendicular to \(u\); if collinear, choose any \(n_0\perp u\). Their projections form a diameter through \(0\) in \(n_0^\perp\), since \(x\cdot u>0>y\cdot u\). Thus every radial chord of that shadow is diametral. In a planar body with this property, its radial point in every direction is supported by a line normal to that direction (otherwise the chord can be exceeded); in particular radial length equals support in every direction. This forces constancy: support in one direction is at least the support in the other multiplied by the cosine of their angle, and subdividing any arc into \(N\) equal pieces bounds the total variation between endpoints by \(O(1/N)\). Hence the shadow is the disk of radius \(R\) centered at zero.

For every unit horizontal \(v\in n_0^\perp\) all lifts of \(Rv\) and \(-Rv\) have equal \(n_0\)-coordinate, since their horizontal distance already equals the diameter. Each of the two fibers is a singleton. Write its lift as \(Rv+t(v)n_0\), where \(t\) is continuous (compactness and fiber uniqueness) and even. If any \(t(v)=0\), every projection onto a plane containing \(v\) has a diametral chord through zero and is a disk of radius \(R\); all supports then equal \(R\). In the remaining case \(t\) has one strict sign on the connected horizontal circle; orient \(n_0\) so \(t>0\). Comparing the lifts of \(Rv,-Rw\) gives \(|t(v)-t(w)|\le R|v-w|\). The diameter bounds the width in every unit direction by \(2R\); using the two rim lifts gives, uniformly,
\[
  0\le \tilde h(v+z n_0)-R-z t(v)
          \le 2R(\sqrt{1+z^2}-1)\le R z^2. \tag{1}
\]
For \(u=\cos q\,v+\sin q\,n_0\) let \(f(u)=h(u)\), \(g(u)=h(-u)\). In the cylinder coordinates \((\theta,q)\) (azimuth and latitude) both are locally uniformly semiconvex: they are suprema of smooth functions \(x\cdot u(\theta,q)\) or \(-x\cdot u(\theta,q)\) with uniformly bounded second derivatives. Here semiconvex means that adding a fixed positive multiple of the squared coordinate norm makes a function convex locally. At almost every \(q\) near zero, their latitude derivatives are \(t(v)+O(|q|)\), \(-t(v)+O(|q|)\) uniformly. Indeed the function in (1) is convex in \(z\); upper and lower secants at \(z\pm |z|/2\) give its derivative \(t(v)+O(|z|)\); normalize and put \(z=\tan q\). Thus on a uniform belt \(f\) strictly increases and \(g\) strictly decreases in latitude, with slopes bounded away from zero.

Every planar shadow has a \(C^{1,1}\) radial function \(r>0\), regardless of regularity of \(h\). The reciprocal of \(r\) is the support of its polar, semiconvex in the angular coordinate as the supremum of sinusoids of bounded amplitude. Its positive reciprocal is semiconcave, by the midpoint inequality and the Lipschitz bound, and \(r(\theta)+r(\theta+\pi)\) constant makes it also semiconvex. The resulting \(C^1\) radial curve has a unique normal at every point. In an orthonormal pair \(u,w\), the two radial values in the plane are
\[
 R_+=\min_s\tilde h(u+s w),\qquad R_-=\min_s\tilde h(-u+s w).
\]
Indeed the minimizing vector is the unique normal at the corresponding radial point normalized to have dot product 1 with the radial unit vector. If the minimizers are \(s_+,s_-\), the normal's orthogonality to the radial tangent gives \(R_+'=-s_+R_+\), \(R_-'=s_-R_-\) under the rotation \(u'=w\), \(w'=-u\). Hence \(s_+R_+=s_-R_-\). At a point where both \(f,g\) are differentiable, convexity and uniqueness of the minimizers give signs \(\operatorname{sgn}(s_+)=-\operatorname{sgn}df(w)\) and \(\operatorname{sgn}(s_-)=\operatorname{sgn}dg(w)\) for every \(w\). Therefore the two spherical gradients are oppositely parallel (or both zero), almost everywhere.

For \(s\) in a small common interval around \(R\), all level curves \(f=s\) in the belt have the form \(q=q(\theta,s)\), continuous and uniformly Lipschitz in \((\theta,s)\), by the strict latitude slopes and Lipschitz support. The change \((\theta,q)\leftrightarrow(\theta,f)\) is bi-Lipschitz. In these coordinates the Lipschitz \(g\) has zero azimuthal derivative almost everywhere, by the gradient relation. Fubini, absolute continuity in azimuth, and continuity then give
\[
    g(u)=G(f(u)),\qquad \Phi(s)=s+G(s)
\]
on the whole smaller belt, with \(G\) decreasing and bi-Lipschitz on the common level interval. Also \(G\) and \(\Phi\) are semiconvex in \(s\): along a fixed meridian, at almost all points \(G'=g_q/f_q\), and this negative ratio is increasing in both \(g_q<0\) and \(f_q>0\). The meridional derivatives of \(f,g\) each decrease by at most \(C\Delta q\) as latitude increases; with denominators bounded below and \(\Delta q\lesssim\Delta s\), the ratio decreases by at most \(C'\Delta s\). This is the one-dimensional semiconvexity condition.

## 2. A constant rim lift and the level curvature

For a horizontal unit \(a\), put \(w\perp a\) in the horizontal plane. Tilt to \(E_b=\operatorname{span}(w,\sqrt{1-b^2}a+b n_0)\), \(b>0\) small. At either radial direction \(\pm w\), let \(k\) be the minimizing parameter along the tilted basis vector. Its horizontal component has norm \(\ell=\sqrt{1+(1-b^2)k^2}\). From (1) and the trial \(k=0\),
\[
 R(\ell-1)\le b\,|k|\max t
\]
for a minimizer, hence \(k=O(b)\) (first exclude \(|k|\ge1\) using \(\ell-1\gtrsim|k|\), then use \(\ell-1\gtrsim k^2\)). Uniformly on this range, (1) gives the support \(R+Rk^2/2+b k t(w)+o(b^2)\); evenness of \(t\) treats both signs of \(w\). Minimizing the quadratic and testing its minimizer produces
\[
             c(E_b^\perp)=2R-b^2 t(w)^2/R+o(b^2). \tag{2}
\]
The maximum support in this shadow satisfies \(M(E_b^\perp)=R+b\,H_T(a)+O(b^2)\), where \(H_T(a)=\max_{v\text{ horizontal}}t(v)\,a\cdot v\). To see this, write every unit direction in the tilted circle in the two displayed basis directions: its latitude is \(b(a\cdot v)+O(b^3)\) and horizontal direction differs by \(O(b^2)\) from \(v\); apply (1) and the Lipschitz bound for \(t\). This maximum support is the maximum radial length (both are the maximum norm of a point in the shadow). At a radial maximum the radial derivative and also its opposite are zero, so both normals are radial. Thus, for all normals sufficiently close to \(n_0\), not just for a fixed tilt, we have
\[
                c(n)=\Phi(M(n)), \qquad
                M(n)=\max_{x\in K}|\operatorname{proj}_{n^\perp}x|. \tag{3}
\]
For each fixed \(a\), the continuous map \(b\mapsto M(E_b^\perp)-R\) takes every sufficiently small positive value \(x\) with some \(b\to0\): take the first crossing on \([0,2x/H_T(a)]\), using \(H_T(a)>0\). By (2) and (3), the limit
\[
 \lim_{x\downarrow0}\frac{2R-\Phi(R+x)}{x^2}
       =\frac{t(a^\perp)^2}{R\,H_T(a)^2}
\]
exists and is independent of \(a\). Since \(\max t=\max H_T\), taking maxima in the constant proportionality forces \(H_T(a)=t(a^\perp)\). Also \(H_T(a)\ge t(a)\); the quarter turn applied twice returns the same \(t\) by evenness. Hence \(H_T(a)=t(a)\). The support inequality \(t(a)\ge t(v)\,a\cdot v\) and its reverse, subdividing arcs as in §1, show \(t(v)\equiv T>0\). In particular
\[
 \Phi(R+x)=2R-\frac{x^2}{R}+o(x^2),
 \qquad \Phi'(R+x)=-\frac{2x}{R}+o(x). \tag{4}
\]
The derivative statement holds for both one-sided derivatives: for fixed small \(\epsilon>0\), bound the slopes by the secants from \((1-\epsilon)x\) and \((1+\epsilon)x\) with semiconvex error \(O(\epsilon x)\), then let \(\epsilon\downarrow0\). Thus \(\Phi\) is strictly decreasing for small \(x>0\).

Here is the second-order radial rule used below, including in the nonsmooth step. If planar support at a stationary normal has Peano expansion \(H+(A/2)\phi^2+o(\phi^2)\), then \(H+A>0\), and radial length at the same direction has second Peano coefficient \(HA/(H+A)\) in derivative convention. Indeed the nearby minimizing normal \(\phi(\theta)=\theta-\arctan(r'(\theta)/r(\theta))\) is Lipschitz with \(\phi(0)=0\), and the ratio to minimize is \(h(\phi)/\cos(\phi-\theta)\). Its quadratic expansion is \(H+\tfrac12(A+H)\phi^2-H\phi\theta+\tfrac12H\theta^2\) for \(\phi=O(\theta)\). The support convexity condition gives \(H+A\ge0\). If equality held, the trial \(\phi=B\theta\) for any fixed \(B\) would violate the lower quadratic bound from \(r\in C^{1,1}\) and \(r'(0)=0\). Thus \(H+A>0\), and the quadratic minimum is exact to \(o(\theta^2)\) by testing its minimizer and using the Lipschitz bound on the actual minimizer.

Consider almost every point \(u\) with \(s=f(u)>R\) in the belt: take \(f\) twice Alexandrov differentiable there and \(\Phi\) twice Alexandrov differentiable at \(s\). The excluded set has two-dimensional measure zero by the bi-Lipschitz change of coordinates above and the Alexandrov theorem for semiconvex functions. Let \(N=\nabla_{S^2}f/|\nabla_{S^2}f|\), \(V\) a unit tangent to the level, and \(A=\nabla^2_{S^2}f(V,V)\). The normal \(N\) is close to \(n_0\) on a small belt. For instance, support points in normals tending to a horizontal vector converge to its unique rim lift, uniformly by compactness, so the tangential gradient tends uniformly to \(T n_0\) at differentiability points. In the plane \(\operatorname{span}(u,V)\) both opposite support derivatives are zero. The radial points are therefore on these same normals and \(c(N)=\Phi(s)\). By (3) and decreasingness, \(M(N)=s\). Thus \(A\le0\).

In fact \(A<0\) at every such good point. For any fixed central plane \(P\), the restriction of \(c(n)\) to its unit circle equals the width of \(K\cap P\) at the direction perpendicular to \(n\) in \(P\): the preimage of the radial line in \(n^\perp\) is precisely \(P\). Consequently \(c\) is semiconvex on each normal great circle, uniformly, and \(M\) is Lipschitz in \(n\) by its definition. Set \(N_\delta=N\cos\delta+V\sin\delta\). Semiconvexity gives \(c(N_\delta)\ge c(N)+l\delta-C\delta^2\) for some slope \(l\). Use (3) and the second Peano expansion of \(\Phi\) at \(s\), whose derivative is strictly negative. Because \(M(N_\delta)-s=O(|\delta|)\), this implies \(M(N_\delta)\le s+(l/\Phi'(s))\delta+C'\delta^2\). But \(u\in N_\delta^\perp\), so \(M(N_\delta)\ge s\) on both sides and \(l=0\). In that plane the geodesic starting from \(u\) in tangent \(V\cos\delta-N\sin\delta\), evaluated at angle \(-B\delta\), has support
\[
     s+\big(|\nabla f|B+\tfrac12 A B^2\big)\delta^2+o(\delta^2)
\]
by the two-variable Alexandrov expansion, for each fixed \(B>0\). If \(A=0\), choosing \(B>C'/|\nabla f|\) contradicts the upper bound. This proves the claimed strict branch without assuming any strictly positive classical curvature.

On the first tangent plane, the opposite second coefficients are \(A,G'(s)A\). Apply the second radial rule to their constant sum and cancel the nonzero \(A\):
\[
 A=-a(s),\qquad a(s)=\frac{sG(s)(1+G'(s))}{G'(s)(s+G(s))}>0,\qquad
                  a(R+x)=x(1+o(1)). \tag{5}
\]
The asymptotic follows from (4). On the negligible exceptional levels define \(a(R+x)=x\), keeping the estimates.

## 3. Ancient parabolic comparison makes the belt rotational

The level graph \(q=q(\theta,s)\) is **uniformly** \(C^{1,1}\) in \(\theta\) for all these \(s\), not just almost every \(s\). For two nearby azimuths take the midpoint of their lifted points in cylinder coordinates. Semiconvexity bounds the value of \(f\) at that midpoint by \(s+C(\Delta\theta)^2\), since the level graph is uniformly Lipschitz. The strictly increasing latitude slope bounds the midpoint latitude from above by the correct middle latitude plus \(C'(\Delta\theta)^2\). Use \(g\), which is constant on the same level but strictly decreases in latitude, to bound it from below. The two midpoint inequalities are precisely uniform semiconcavity and semiconvexity, giving the assertion. From \(t\equiv T\) and (1),
\[
            q(\theta,R+x)=x/T+O(x^2)
\]
uniformly. Therefore \(\|q_\theta\|_\infty=O(x)\): use the uniform Lipschitz bound for the derivative and difference quotients over azimuth distance \(x\).

Reparametrize by time \(\tau\) with \(d\tau/ds=1/a(s)\). This is locally bi-Lipschitz, and \(x=s-R=\exp((1+o(1))\tau)\) as \(\tau\to-\infty\), by (5). For almost every \((\theta,\tau)\), the signed geodesic curvature of the level, toward larger \(f\), is \(-A/|\nabla f|=a(s)/|\nabla f|\), by twice differentiating the level identity, and its normal velocity as \(s\) increases is \(1/|\nabla f|\). Accordingly, in \(\tau\) the curve moves with normal speed equal to that curvature. More explicitly, writing \(p=q_\theta\), the spherical metric \(dq^2+\cos^2q\,d\theta^2\) gives the following equality almost everywhere:
\[
       q_\tau={q_{\theta\theta}+\sin q\cos q+2\tan q\,p^2
                         \over \cos^2 q+p^2}
             =D(q,p)\,q_{\theta\theta}+B(q,p). \tag{6}
\]
For the curvature formula the velocity of the graph is \((1,p)\) in \((\theta,q)\), its covariant acceleration \((-2\tan q\,p,\ q_{\theta\theta}+\sin q\cos q)\), and its inward unit normal is proportional to \((-p/\cos^2q,1)\). The normal speed of a time-varying graph is \(q_\tau/\sqrt{1+p^2/\cos^2 q}\), so the factors cancel as stated. The almost-everywhere graph differentiation follows from the bi-Lipschitz \((\theta,q)\leftrightarrow(\theta,s)\) change and the local time reparametrization: at a good point the Peano Hessian of \(f\) and the first and second azimuth derivatives of the \(C^{1,1}\) graph give \(A\) in the level identity, and its ordinary first derivatives give the normal speed. The graph is locally jointly Lipschitz in \((\theta,\tau)\), with uniform bound on the azimuth second derivative.

For a fixed azimuthal rotation put \(q_1(\theta,\tau)=q(\theta+\alpha,\tau)\), \(q_2=q(\theta,\tau)\), \(W=q_1-q_2\). Subtracting (6) gives, almost everywhere,
\[
             W_\tau=D(q_1,q_{1,\theta})W_{\theta\theta}
                         +E\,W_\theta+L\,W.
\]
Use straight line segments between \((q_1,q_{1,\theta})\) and \((q_2,q_{2,\theta})\) in the coefficient differences. The diffusion is uniformly positive and uniformly Lipschitz in \(\theta\); \(E,L\) are bounded, since \(q_{2,\theta\theta}\) is bounded. On a sufficiently early time interval \(L\le1+\epsilon\) for any chosen \(\epsilon>0\): the term from \(\partial_q D\) tends uniformly to zero even after multiplication by the bounded second derivative, and \(\partial_q B\to1\), as both \(q,p\to0\).

For completeness the maximum estimate is valid at exactly this regularity. On any finite subinterval starting at \(\tau_0\), subtract \(\|W(\cdot,\tau_0)\|_\infty\exp((1+\epsilon)(\tau-\tau_0))\) from \(W\). The resulting \(Z\) satisfies \(Z_\tau\le D Z_{\theta\theta}+E Z_\theta+LZ\) a.e. Multiply by \(Z_+\), integrate periodically in \(\theta\), and use \(DZ_{\theta\theta}=\partial_\theta(DZ_\theta)-D_\theta Z_\theta\). The uniformly positive diffusion absorbs the bounded drift by Cauchy–Schwarz, giving \(\frac{d}{d\tau}\int Z_+^2\le C\int Z_+^2\); the initial value is zero. Integration by parts and the time chain rule apply to the jointly locally Lipschitz graph with bounded spatial second derivatives and spatially Lipschitz \(D\). Apply the same to \(-W\). Thus
\[
 \|W(\cdot,\tau)\|_\infty
     \le O(x(\tau_0)^2)\exp((1+\epsilon)(\tau-\tau_0)).
\]
With \(0<\epsilon<1\), let \(\tau_0\to-\infty\). The right side vanishes. Hence all sufficiently early level circles are exactly horizontal. This proves that \(h(u)=S(n_0\cdot u)\) on a one-sided small belt; the other side follows from \(g=G(f)\) and antipodes. The profile has \(S(0)=R\), \(S'(0)=T\), and is initially only Lipschitz and semiconvex. No smooth ancient-flow classification or unproved regularization is used.

## 4. Scalar regularity and the final incompatible jets

Write \(F(t)=S(t)\), \(J(t)=S(-t)\) for small \(t>0\). In the great circle tangent to the latitude at axial coordinate \(t\), the opposite local support profiles are \(F(t\cos\phi)\), \(J(t\cos\phi)\). At almost every \(t\) their second Peano coefficients are \(-tF'(t),-tJ'(t)\), obtained using only first differentiability at \(t\). The second radial rule gives
\[
 \lambda=\frac{F'}{1-tF'/F}=-\frac{J'}{1-tJ'/J},\qquad
 F'=\frac{u}{1+t u(1/F+1/J)},\quad u=S'(-t). \tag{7}
\]
The last expression is smooth and increasing in \(u\), with derivative bounded away from zero on the small interval and all bounded slope values there. For good \(t_2>t_1>0\), semiconvexity bounds \(F'(t_2)-F'(t_1)\) from below by \(-C(t_2-t_1)\) and \(u(t_2)-u(t_1)\) from above by \(C(t_2-t_1)\). The last relation in (7), with \(F,J\) Lipschitz and its right side increasing in \(u\), bounds \(F'(t_2)-F'(t_1)\) from above by \(C'(t_2-t_1)\). Inverting that relation also makes \(u\) Lipschitz on the good set. Extend and integrate the derivatives to see that \(S\) is \(C^{1,1}\) across the equator (the Lipschitz derivatives on either side both tend to \(T\) by the Taylor slope at zero).

For each sufficiently small \(t<0\) at which \(S'\) is differentiable put \(b^2=-t(S-tS')/S'\); it is positive and \(b^2>t^2\). A plane with projected axial length \(b\) has the support \(h_b(\phi)=S(b\cos\phi)\). At the normal \(\phi\in(0,\pi)\) with \(b\cos\phi=t\), the radial point lies on the positive perpendicular axis: the first coordinate of the support point is \([tS+(b^2-t^2)S']/b=0\), the second is \(\sin\phi(S-tS')>0\). The radial angle is \(\theta=\phi+\arctan(h_b'/h_b)\), and its inverse is Lipschitz; hence its derivative at this normal is positive (the angle map is increasing, and differentiating the inverse Lipschitz bound gives a strict lower bound). The radial length has second derivative there. Reflection in the projected axial line sends \(\theta\) to \(-\theta\), so equichordality makes the radial profile have a constant reflection sum about \(\theta=\pi/2\); therefore its second derivative is zero there. In general \(r'(\theta)= \sqrt{h_b^2+(h_b')^2}\,h_b'/h_b\). Differentiating gives \(r''=0\) exactly when \(h_bh_b''(h_b^2+2(h_b')^2)=(h_b')^4\). Using \((h_b')^2=-tSS'\) and \(h_b''=(b^2-t^2)S''-tS'\) gives
\[
                  S''=-\frac{(S')^2(S-tS')}{S(S-2tS')}. \tag{8}
\]
This holds almost everywhere on the negative interval. Because \(S'\) is Lipschitz, it integrates to the classical smooth ODE, up to \(0\) on that side. Equation (7) then makes the positive profile smooth up to \(0\) as well.

For the other Taylor identity, at a stationary normal with local support \(H(1+a\phi^2/2+b_4\phi^4/24+o(\phi^4))\) and the corresponding first-derivative expansion, the fourth radial coefficient in derivative convention is \(H(b_4+6a^3+5a^4)/(1+a)^4\). Indeed \(\theta=(1+a)\phi+(b_4/6-a^2/2-a^3/3)\phi^3+o(\phi^3)\); invert and use \(r^2=h^2+(h')^2\). For the opposite support profiles \(F(t\cos\phi), J(t\cos\phi)\) their \(a,b_4\) are \(-t F'/F,(t F'+3t^2 F'')/F\) and the \(J\)-analogues. Put \(x=t\lambda/F\), \(y=-t\lambda/J\). Equation (7) gives \(1-tF'/F=(1+x)^{-1}\), \(1-tJ'/J=(1+y)^{-1}\), and differentiating gives
\[
 F''=\lambda'/(1+x)^2-\lambda^2/[F(1+x)^3],\quad
 J''=-\lambda'/(1+y)^2-\lambda^2/[J(1+y)^3].
\]
The fourth coefficients sum to zero. Substitution gives \(3t^2\lambda'((1+x)^2-(1+y)^2)-6(Fx^3+Jy^3)=0\): apart from the \(\lambda'\) term the two contributions are \(F(x-6x^3),J(y-6y^3)\), with \(Fx+Jy=0\). Cancel \(t^3\lambda(1/F+1/J)\ne0\) and retain (7):
\[
 F'=\frac{\lambda F}{F+t\lambda},\qquad
 J'=-\frac{\lambda J}{J-t\lambda},\qquad
 \lambda'=\frac{2\lambda^2(1/F-1/J)}
                    {2+t\lambda(1/F-1/J)}. \tag{9}
\]
This is a smooth ODE across \(t=0\) with \(F(0)=J(0)=R,\ \lambda(0)=T\); by uniqueness and its reflection symmetry (swap \(F,J\) and replace \(t\) by \(-t\)), it smoothly glues the two profiles and makes \(\lambda\) even.

Finally rescale \(S(0)=1\) and write \(\eta=S'(0)>0\). In (9), \(\lambda'(0)=0,\lambda''(0)=-2\eta^3\). Integrate \(F'=\lambda/(1+t\lambda/F)\) with even \(\lambda\) to obtain
\[
        S(t)=1+\eta t-\tfrac12\eta^2t^2+\tfrac13\eta^3t^3
                       -\tfrac58\eta^4t^4+O(t^5).
\]
But the right side of (8), using the first four displayed terms, is \(-\eta^2+2\eta^3t-\tfrac72\eta^4t^2+O(t^3)\). It forces the fourth Taylor coefficient to be \(-7\eta^4/24\), different from \(-5\eta^4/8\). This contradicts \(\eta>0\). Thus the nonzero rim case is impossible, and §1 gives the centered ball.