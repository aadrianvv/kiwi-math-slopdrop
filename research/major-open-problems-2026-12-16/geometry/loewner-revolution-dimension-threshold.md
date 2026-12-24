# Centroid-preserving oblique sections of convex bodies of revolution in dimensions three and four

Private research candidate, 17 December 2026. **Independent proof checks passed; the unrestricted problem was already solved (see below).**

**Theorem.** A convex body of revolution \(K\subset\mathbb R^d\), \(d=3\) or \(4\), admits a hyperplane through \(c(K)\) that has centroid \(c(K)\) and is genuinely oblique to the axis: it neither contains the axis nor is perpendicular to it. Its rotations about the axis give a continuum of distinct centroid-preserving hyperplanes. Convex bodies may be nonsmooth.

[Myroshnychenko–Tatarko–Yaskin, Adv. Math. 2025, Theorem 3](https://arxiv.org/html/2404.15188v2#S4) construct a convex body of revolution with just one centroid-preserving hyperplane in every \(d\ge5\). Together the two statements establish the exact dimension onset for such examples within bodies of revolution. The unrestricted Grünbaum/Loewner problems (1961/Problem 28 of Fenchel's *Proceedings of the Colloquium on Convexity, 1965*, published 1967, as cited in [the MTY introduction and reference F](https://arxiv.org/html/2404.15188v2#S1)) were already solved: [Wang–Xiong–Yang, arXiv:2606.19865v2](https://arxiv.org/html/2606.19865v2#S1), Theorem 1.1, first posted 18 June and revised 31 July 2026, proves the unrestricted minimum is one for every \(d\ge3\) by a hemispherical-transform/Morse construction. Our theorem gives a strict symmetry restriction on those minimizers in dimensions three and four: none can be bodies of revolution. The earlier [hyperbolic/functional paper](https://arxiv.org/html/2606.04482v2#S1) documents the old gap, not the current unrestricted status. No earlier identical revolution theorem was located in the priority check; the argument here is not a new solution of unrestricted Loewner.

## 1. Radial coordinates

The centroid lies on the rotation axis by invariance; translate it to the origin and use the axis \(e_d\). Let \(g=p_K\) be the Minkowski gauge on \(\mathbb R^d\), a finite positive homogeneous convex function, positive away from zero. On \(t\ge0\), write
\[
  r_\pm(t)=\frac{1}{g(e_1\pm t e_d)},\qquad
  H(t)=t\bigl(r_+(t)^d-r_-(t)^d\bigr),\qquad
  J(T)=\int_0^T H(t)\,dt .
\]
Then each \(r_\pm>0\) is locally Lipschitz and \(O((1+t)^{-1})\) as \(t\to\infty\), by the inner and outer radii of \(K\). For a point \(u\) on the unit sphere with \(u_d=z\ge0\), set \(t=z/\sqrt{1-z^2}\); origin-centered spherical coordinates and rotational invariance give \(\rho_K(u)=\sqrt{1+t^2}\,r_+(t)\). For \(u_d=-z\) use \(r_-\).

Integrating the \(e_d\)-component of the body moment in spherical radial coordinates, its vanishing is equivalent to
\[
 \int_0^1 z(1-z^2)^{(d-3)/2}
              \bigl(\rho_+(z)^{d+1}-\rho_-(z)^{d+1}\bigr)\,dz=0 .
\]
Here \(\rho_\pm(z)\) are the two radii at axis coordinates \(\pm z\). Substituting \(z=t/\sqrt{1+t^2}\) cancels every factor of \(1+t^2\), giving
\[
               \int_0^\infty t(r_+(t)^{d+1}-r_-(t)^{d+1})\,dt=0.       \tag{1}
\]

Now let a hyperplane \(P\) through zero have \(q=|\operatorname{proj}_{P}e_d|\in(0,1)\); these are exactly the genuinely oblique hyperplanes. Its central section moment vector is fixed by all horizontal orthogonal transformations preserving its normal, hence lies in the line spanned by \(\operatorname{proj}_{P}e_d\). (A body of revolution is invariant under the full horizontal orthogonal group since each rotational orbit is a whole horizontal sphere.) Therefore the moment is zero if and only if its axis component is zero. In \(S(P)\) the coordinate \(z=u_d\) has support \([-q,q]\) and a positive constant times density \((1-z^2/q^2)^{(d-4)/2}/q\). Thus the sign of this component is the sign of
\[
        \int_0^q z(q^2-z^2)^{(d-4)/2}
                \bigl(\rho_+(z)^d-\rho_-(z)^d\bigr)\,dz.
\]
Let \(T=q/\sqrt{1-q^2}\). The same substitution cancels the \(t\)-dependent factors of \(1+t^2\) and leaves, up to a positive \(T\)-dependent multiplier, the function
\[
     A_d(T)=\int_0^T (T^2-t^2)^{(d-4)/2}H(t)\,dt.                  \tag{2}
\]
This is continuous for \(T>0\); for \(d=3\) one can write it as \(\int_0^1 H(Tv)/\sqrt{1-v^2}\,dv\). Thus absence of an oblique zero would make \(A_d(T)\) have a constant strict sign for \(T>0\). Reflect the axis if necessary so that this sign is positive.

For \(d=4\), (2) is \(J(T)\). For \(d=3\), Abel self-composition implies \(J(T)>0\) as well:
\[
    \int_0^T \frac{s A_3(s)}{\sqrt{T^2-s^2}}\,ds
      =\frac{\pi}{2} J(T).
\]
Indeed the inner integral after interchanging \(t,s\) is \(\int_t^T s\,ds/\sqrt{(T^2-s^2)(s^2-t^2)}=\pi/2\) by setting \(y=(s^2-t^2)/(T^2-t^2)\). Absolute integrability on bounded intervals follows from continuity of \(H\) and this same inner integral. We have reduced both cases to \(J(T)>0\) for every \(T>0\).

## 2. A monotone-weight contradiction

For positive \(a,b\), define
\[
   \Phi(a,b)=\frac{a^{d+1}-b^{d+1}}{a^d-b^d}
      =\frac{d+1}{d}\,
         \frac{\int_{\min(a,b)}^{\max(a,b)} x^d\,dx}
              {\int_{\min(a,b)}^{\max(a,b)} x^{d-1}\,dx},
   \qquad
   \Phi(a,a)=\frac{d+1}{d}a .
\]
This is a constant multiple of a weighted mean on the intervening interval, and is increasing in either endpoint: raising the lower bound removes only smaller values, while raising the upper bound adds only larger values. The symmetry and continuity handle crossing of the endpoints. Write \(w(t)=\Phi(r_+(t),r_-(t))\). Then (1) is \(\int_0^\infty w(t)J'(t)\,dt=0\). The function \(J\) is bounded by the radial decay, and \(w(t)=O((1+t)^{-1})\), so the boundary term \(w(T)J(T)\) tends to zero at infinity.

The crucial geometry is that \(g_+(t)=g(e_1+t e_d)\) and \(g_-(t)=g(e_1-t e_d)\) are the two sides of one finite convex function of real slope. Their right derivatives at zero sum to a nonnegative number, by convexity. If \(g_-'(0+)<0\), then \(g_+'(0+)>0\); this gives \(r_-(t)>r_+(t)\) for small positive \(t\) and hence \(J(T)<0\) for small \(T\), impossible. So \(g_-\) is nondecreasing and \(r_-\) nonincreasing.

If \(g_+'(0+)\ge0\), the same is true of \(r_+\), so \(w\) is nonincreasing throughout. Integration by parts gives
\[
                 \int_0^\infty w J'=-\int_0^\infty J\,dw>0 .
\]
The strict inequality follows since \(J>0\) for positive finite arguments, \(w>0\) and \(w(t)\to0\) (thus \(-dw\) gives positive mass to some compact subinterval of positive arguments). This contradicts (1).

If \(g_+'(0+)<0\), then \(g_-'(0+)>0\), so \(r_-\) is strictly decreasing. At small positive \(t\) one has \(r_+(t)>r_-(t)\). Later a strict opposite inequality must hold at some argument, or (1) is strictly positive directly. Let \(T_1>0\) be the first equality of the two radii after their initial strict inequality. At that point \(r_+(T_1)=r_-(T_1)<r_-(0)\). Hence \(g_+(T_1)>g_+(0)\), and convexity makes \(g_+\) nondecreasing on \([T_1,\infty)\). Both radii are consequently nonincreasing there and so is \(w\). Before \(T_1\), \(J'\ge0\) and
\[
     w(t)\ge\frac{d+1}{d}r_-(t)\ge
                 \frac{d+1}{d}r_-(T_1)=w(T_1).
\]
Thus
\[
   \int_0^\infty w J'
      \ge w(T_1)J(T_1)+\int_{T_1}^\infty w J'
      =-\int_{T_1}^\infty J\,dw>0
\]
by the same strictness, again impossible. All integrations by parts are legitimate for the locally Lipschitz functions, or as Stieltjes integration and limits. Therefore (2) has a zero at a finite \(T>0\), proving the oblique claim. Rotations around the axis produce continuum many distinct unoriented normals at this tilt.

## Boundary of the method

The key transfer is from a one-sign tilted-section function to one-sign cumulative \(J\). It follows immediately in dimension four and by a positive Abel integration in dimension three. The kernel in (2) has a positive exponent in dimension five and higher; those transforms do not give this transfer, consistent with the known counterexamples. Without rotational symmetry there is neither a single meridian pair \(r_\pm\) nor a reduction of the entire section moment vector to its axis component; the proof is about the restricted symmetry class only.
