# Intrinsic endpoint sets of dimension d−1 in every convex hypersurface dimension

Research proof, 18 December 2026. Awaiting independent review; not externally refereed. Same project as [the two-dimensional pyramidal example](riviere-convex-surface-endpoints-dimension-one.md), not a second problem count.

**Theorem.** For every \(d\ge2\) there is a full-dimensional convex body \(K\subset\mathbb R^{d+1}\) such that the set of points of \(\partial K\) which are not interior to any intrinsic minimizing segment has Hausdorff dimension exactly \(d-1\).

This answers affirmatively, in every dimension, the existence question on p. 16 of [Rivière's 2017 author's slides](https://imar.ro/CFM/Riviere.pdf#page=16): can this dimension exceed \(\max(d-2,d/3)\)? In particular it gives infinite \(\mathcal H^{d/3}\), answering [Rivière 2015, Question 1.3](https://journalofconvexanalysis.com/articles/jca22026/). It is an existence theorem, not a theorem on typical bodies or a claim that \(d-1\) is maximal over all bodies. Rivière's [earlier chapter](https://doi.org/10.1007/978-3-319-28186-5_8) works at \(d-2\) by a different explicit construction. The solid bodies here have an extrinsic crease at the rim.

## 1. Meridional geometry and a warped cone chart

Make a strictly convex \(C^1\) planar curve \(b=(u,r)\) symmetric in both axes by reflecting its first quadrant, whose tangent is \((\cos\psi,-\sin\psi)\) in unit-speed traversal from top to right, with \(\psi\) increasing from \(0\) to \(\pi/2\) as a Lebesgue-plus-Cantor distribution function as in the two-dimensional construction. More explicitly its quarter coordinates at time \(s\) are \((\int_0^s\cos\psi,\int_s^1\sin\psi)\); the derivative and normals agree at the reflection joins. Use disjoint Cantor supports of dimensions \(\beta_j\uparrow1\), all in the central part of this quarter. Positive Lebesgue weight makes the tangent strictly turn. Use counterclockwise unit-speed traversal in the analysis below, and write \(e=b'\), \(\nu=Je\) for the inward normal, \(\theta\) for the increasing tangent angle, and \(h=-b\cdot\nu>0\). Denote by \(E\) the union of the Cantor supports on the chosen upper arc, where \(r>0\) and \(\nu_r<0\). For every \(s_0\in E\), along a signed sequence \(t\to0\), the meridian departure
\[
 F(t)=\nu(s_0)\cdot(b(s_0+t)-b(s_0))\quad\text{satisfies}\quad F(t)/t^2\to\infty .
                                                                    \tag{1}
\]
This follows because one side of each small interval around a Cantor point captures mass \(\gtrsim_j |t|^{\beta_j}\), which forces the corresponding angle increment throughout an adjacent interval of comparable length on that side. The dimension of \(E\) is \(1\).

Rotate the upper meridian in the last \(d-1\) coordinates to obtain a strictly convex base \(D\subset\mathbb R^d\), with rim points \(b_\omega(s)=(u(s),r(s)\omega)\), \(\omega\in S^{d-2}\). The radial subgraph is convex by the triangle inequality and is strictly convex: distinct meridional pairs have a strictly interior chord by planar strict convexity; equal pairs with different positive-radius angular coordinates have a strictly smaller middle radius. Take \(K=\operatorname{conv}((D,0),A)\), \(A=(0,\ldots,0,H)\), \(H>0\).

Use local coordinates at any selected rim point with \(r>0\). In a fixed meridional 3-plane put \(\lambda=\sqrt{|b|^2+H^2}\), \(U=(b,-H)/\lambda\), and \(\phi\) equal to spherical arclength along \(U\). For radial distance \(\varrho\) from \(A\), let \(q=(\varrho\cos\phi,\varrho\sin\phi)\). Rotation of the meridional cone gives the exact local side metric and side domain
\[
       |dq|^2+W(q)^2\,|d\omega|_{S^{d-2}}^2,\qquad
       W(q)=\varrho\, U_r(\phi),\qquad 0<\varrho\le\lambda(s(\phi)).      \tag{2}
\]
Indeed the physical rotational radius is \(\varrho U_r\), the meridional metric is \(|dq|^2\), and the azimuthal directions are orthogonal to it. For \(d=2\), the angular coordinate has no derivative. Locally we also use (2) on a small extension past the rim, where \(W>0\) is \(C^1\). Its developed meridional rim is \(\Gamma(s)=\lambda(s)(\cos\phi(s),\sin\phi(s))\), with unit speed and tangent angle \(\Theta\) satisfying
\[
                    d\Theta=\frac{h}{\sqrt{h^2+H^2}}\,d\theta.           \tag{3}
\]
For completeness, set \(a=\lambda'=b\cdot e/\lambda\); then \(\lambda\phi'=\sqrt{1-a^2}\), \(\Theta=\phi+\arccos a\), and \(da=(1-a^2)ds/\lambda-(h/\lambda)d\theta\), giving (3) by the continuous Stieltjes chain rule. The developed side domain has \(\Gamma\) on its inward (left) side, since it is radially below the rim and \(\phi'>0\). In fixed local orthogonal \(q\)-coordinates \((x,y)\) it is therefore \(y\ge f(x)\) for a strictly convex \(C^1\) function \(f\).

Two signs about the warp will be used. First, \(W\) is concave in a small convex \(q\)-neighborhood of the rim point, even on the extension. Indeed \(T=U_\phi'=(e-aU)/\sqrt{1-a^2}\), where \(e\) is embedded at height zero, and \(N=(H\nu,-h)/\sqrt{H^2+h^2}\) is orthogonal to \(U,T\). With all derivatives taken as continuous Stieltjes measures, \(U\cdot dT=-d\phi\), \(T\cdot dT=0\), and
\[
 N\cdot dT=\frac{H}{\sqrt{H^2+h^2}\sqrt{1-a^2}}\,d\theta\ge0.
\]
Thus \(U_r''+U_r\le0\) as an angular distribution, since \(N_r=H\nu_r/\sqrt{H^2+h^2}<0\). For a smooth angular function \(w(\phi)\), the Hessian of \(\varrho w(\phi)\) has just the angular entry \((w''+w)/\varrho\) in a radial-angular orthonormal frame. Mollifying locally in \(\phi\) and passing to the uniform limit proves the stated concavity for \(W\).

Second, \(\nabla W\cdot\nu_\Gamma<0\) at the rim, with \(\nu_\Gamma\) its inward planar unit normal. Physically its meridional inward conormal is the projection of \(A-b\) perpendicular to \(e\), normalized, namely \((h\nu,H)/\sqrt{h^2+H^2}\). Its radial component is \(h\nu_r/\sqrt{h^2+H^2}<0\). As \(W\) is precisely that physical radial coordinate, the sign follows. Shrinking the rectangular chart, continuity gives
\[
               W_y-f'(x)W_x<0                                             \tag{4}
\]
throughout the small extension, not just on its boundary.

## 2. Minimizing arcs can only cross this rim transversely

Take a hypothetical minimizing segment with the selected rim point \(p=b_{\omega_0}(s_0)\) as an interior point. Any two distinct rim points have their chord in the base and their ambient distance equals their intrinsic distance. A segment having three distinct rim intersections would thus have the middle one in the open chord, impossible by strict convexity of \(D\). A minimizing segment cannot repeat a point; hence we can shrink to a segment with just the intersection \(p\). Each half lies in the interior of one sheet. Both cannot be in the planar base, whose chord avoids the rim.

Nor can both lie in the side. For any short geodesic in the extended metric (2), parametrized at constant speed, its developed part \(q=(x,y)\) satisfies
\[
                         q''=W\nabla W\,|\omega'|_{S^{d-2}}^2.             \tag{5}
\]
This is the \(q\)-component of the Euler–Lagrange equation of the quadratic metric energy. The metric in the small positive-warp chart is \(C^1\) and uniformly positive definite. Short minimizing segments between nearby points of the chart exist by minimization in a fixed compact coordinate ball, and stay in its interior (a coordinate straight competitor is shorter than the cost of exiting). Energy variation makes them \(C^2\): momenta have weak derivative given by continuous metric derivatives times squared velocity, and constant metric speed bounds velocities; the momentum equation first yields continuous velocities and then continuous accelerations. Thus (5) holds without requiring extra regularity of the rim.

By (4), \(g=y-f(x)\) is concave along any such geodesic. In fact for smooth convex mollifications \(f_\epsilon\to f\) in \(C^1\) the second derivative of \(y-f_\epsilon(x)\) is
\[
        W(W_y-f_\epsilon'W_x)|\omega'|^2-f_\epsilon''(x)(x')^2\le0
\]
for all small \(\epsilon\). Pass to the limit. A short extended minimizing segment between two interior side points therefore remains strictly within the side. If the putative segment through \(p\) had both halves on the side, a local extended minimizer works as a competitor on the original surface. The segment through \(p\) would have to be itself an extended minimizer, which contradicts the same concavity: its endpoints have \(g>0\) but the intermediate point \(p\) has \(g=0\).

It remains that the segment has one half in each sheet. Orient both halves from \(p\) toward their respective interior endpoints. In the base the initial unit velocity \(v\) points strictly inward since the chord joins \(p\) to an interior point. In the side a unit initial velocity exists up to the rim: the interior unit-speed geodesic obeys bounded acceleration on the chart, since the metric coefficients are \(C^1\); hence its velocity has a limit. Its planar component is \(q'(0)\). The inward component \(q'(0)\cdot\nu_\Gamma\) is also strictly positive. To see this without a regularity hypothesis on the glued metric, use common seam coordinates \((s,\omega)\) and inward depth measured along the fixed inward vector at \(p\) in each sheet, with opposite signs for the two sheets. These give \(C^1\) charts on each closed half near \(p\). Their limiting metric matrices agree at \(p\): both restrict on the seam to \(ds^2+r(s_0)^2 |d\omega|^2\), and the unit depth direction is orthogonal. The coordinate chord between the two segment points at distance \(a\) from \(p\) has length at most \(a(1+o(1))\) times the limiting metric norm of the difference of their two initial unit velocities in the common chart. Its length must be at least \(2a\); therefore the two unit velocities are antipodal in that chart. Their inward depth magnitudes agree, which gives strict positivity on the side.

## 3. Moving the crossing point strictly shortens the segment

Vary its crossing along the fixed meridian \(\omega_0\) to \(s_0+t\). In the base the straight chord to the fixed endpoint changes length by
\[
                  -v\cdot (b_{\omega_0}(s_0+t)-b_{\omega_0}(s_0))
                                                            +O(t^2).     \tag{6}
\]
In the side let \((q(a),\omega(a))\) be the original half parametrized by arc length from \(p\). Put \(\Delta q=\Gamma(s_0+t)-\Gamma(s_0)\) and use the competitor \((q(a)+\chi(a)\Delta q,\omega(a))\), where \(\chi(0)=1\) and a smooth nonnegative cutoff becomes zero a short distance along the half. This remains in the side for both signs of small \(t\): choose the cutoff supported on an initial interval where the inward defining function \(y-f(x)\) has strictly positive derivative along the original half, by the proved transversality. The perturbed derivative remains positive there by \(C^1\) continuity, and its initial value of the function is zero. Beyond that interval there is no change.

Concavity of \(W\) gives \(W(q+\chi\Delta q)\le W(q)+\chi\nabla W(q)\cdot\Delta q\). The upper bound remains positive, so the metric speed in (2) is bounded above by substituting this upper bound for the warp. The resulting square root may be Taylor expanded with an \(O(|\Delta q|^2)\) uniform remainder, because the original speed is one and the velocities and coefficients are bounded. The first-order integral is
\[
 \Delta q\cdot\int
   \big[\chi' q'+\chi W\nabla W|\omega'|^2\big]\, da
                         =-q'(0)\cdot\Delta q
\]
by (5) and the cutoff endpoints. Hence the side competitor costs at most its original length minus \(q'(0)\cdot\Delta q+O(t^2)\). This is a one-sided Taylor estimate; no second derivatives of \(W\) are used.

By (3) the inward departure of \(\Gamma(s_0+t)\) from its tangent, denoted \(F_\Gamma(t)\), is comparable to \(F(t)\) of (1) for either sign. In both unit-speed curves the tangential displacement is \(t+o(F(t))\), by integrating \(1-\cos v=o(|\sin v|)\) uniformly for all their vanishing angle increments. Add (6) and the side estimate. The linear coefficient in \(t\) is zero (the antipodal tangential velocity identity, or by minimality for both signs and \(F(t)=o(|t|)\)). The total change is bounded above by
\[
          -c_1F(t)-c_2F_\Gamma(t)+o(F(t))+O(t^2),
   \quad c_1=v\cdot\nu_b>0,\quad c_2=q'(0)\cdot\nu_\Gamma>0 .
\]
Along the sequence (1) this is strictly negative, contradicting minimality. Every \(b_\omega(s_0)\) with \(s_0\in E\) is therefore an intrinsic endpoint.

In a compact mixed-radius rim chart its \((s,\omega)\) parametrization is locally bi-Lipschitz, and each Cantor component of dimension \(\beta_j\) times an azimuthal patch has dimension \(\beta_j+d-2\) (take the product of its regular Cantor measure with area on the azimuthal patch for the Frostman lower bound). Hence the endpoint dimension is at least \(d-1\). Every point of the base interior lies in a straight minimizing segment, and every side point off the rim and apex lies in an ambient straight generator segment, also minimizing. The rim \(\partial D\) has dimension \(d-1\), and the single apex cannot increase it. This proves equality, for any \(d\ge2\).
