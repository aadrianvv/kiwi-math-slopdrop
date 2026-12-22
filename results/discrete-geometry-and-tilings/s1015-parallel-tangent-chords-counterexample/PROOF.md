# Equal lengths of the two parallel tangent chords need not force central symmetry

**Theorem.** There are real-analytic strictly convex planar bodies \(K,L\) of positive curvature, with \(L\subset\operatorname{int}K\) and \(L=-L\), such that for every direction the two chords of \(K\) along the parallel supporting lines of \(L\) have exactly equal lengths, but \(K\) is not centrally symmetric about any point. Both bodies can be chosen arbitrarily close to concentric disks.

This refutes [Aguilar–Arteaga, Ayala–Figueroa, Jerónimo–Castro and Morales–Amaya, Conjecture 1](https://arxiv.org/pdf/2308.02956v1#page=3), still in their [February 2026 version](https://arxiv.org/pdf/2308.02956v2#page=3). Its literal conclusion is that \(K\) is centrally symmetric, not that it is similar or homothetic to \(L\). The same paper's Theorem 1 in dimensions at least three, with actual tangent chords in every direction, is different. This construction allows the inner body to vary and does not settle [Ryabogin–Yaskin–Zvavitch, Question 19](https://www.math.ualberta.ca/~vladyaskin/papers/RYZ_survey.pdf), the related question with a prescribed inner Euclidean ball (see also [Makai–Martini, introduction](https://www.renyi.hu/~makai/barlar.pdf#page=2)). No chord length is required to remain fixed as its direction varies.

Let \(m\ge3\) be odd (already \(m=3\) suffices). Take \(K_\epsilon\) with radial curve
\[
                        r_\epsilon(\phi)=1+\epsilon\cos(m\phi).
\]
For \(\epsilon\ne0\) small this is real analytic with strictly positive radial function and curvature, as follows either by \(C^2\)-closeness to the circle or the curvature numerator \(r^2+2(r')^2-r r''>0\). Its rotational symmetry of order \(m\) fixes only the origin, which would have to be its center of symmetry because a bounded body's center is unique. The odd \(m\) radial function is not antipodally even, so \(K_\epsilon\) has no center of symmetry.

Let \(C(\epsilon,\theta,t)\) denote the length of the chord of \(K_\epsilon\) on the line \(x\cdot n_\theta=t\), where \(n_\theta=(\cos\theta,\sin\theta)\). Fix
\[
            \alpha_0=\frac{\pi}{2m},\qquad t_0=\cos \alpha_0\in(0,1).
\]
Near \(\epsilon=0,t=t_0\), this length is real analytic uniformly around the entire azimuthal circle, for both signed offsets \(t,-t\). In fact write \(x=t n_\theta+s n_\theta^\perp\). At \(\epsilon=0\) the two radial-equation roots are \(s=\pm\sqrt{1-t^2}\), and the derivatives of \(|x|-r_\epsilon(\arg x)\) in \(s\) there are \(\pm\sqrt{1-t^2}\ne0\). The angular cosine is analytic away from \(x=0\). The analytic implicit function theorem and compactness give both roots uniformly, and convexity ensures these are the chord endpoints. The offset \(-t\) can equally be evaluated by replacing \(\theta\) by \(\theta+\pi\) at offset \(t\).

Put \(D(\epsilon,\theta,t)=C(\epsilon,\theta,t)-C(\epsilon,\theta,-t)\). Reflection and the \(2\pi/m\) rotation make \(D\) even in \(\theta\) and \(2\pi/m\)-periodic. It satisfies \(D(\theta+\pi)=-D(\theta)\) by the definition of the offsets, hence \(D(\theta+\pi/m)=-D(\theta)\) because \(m\) is odd. It vanishes identically in \((\epsilon,t)\) at each zero of \(\cos(m\theta)\): at \(\theta=\pi/(2m)\) this follows by combining reflection and the sign change, and the other zeros follow by shifts. Also \(D(0,\theta,t)=0\) identically. Thus
\[
           E(\epsilon,\theta,t)=\frac{D(\epsilon,\theta,t)}
                                             {\epsilon\cos(m\theta)}
\]
extends real analytically across both factors, including their intersections. Explicitly divide first by \(\epsilon\) in the analytic Taylor series (or integrate the derivative along the segment from \(0\) to \(\epsilon\)); the resulting analytic function still vanishes on each fixed nodal azimuth, and division by its simple angular factor is analytic there. The extension is \(\pi/m\)-periodic.

At \(\epsilon=0\), for the offset \(+t\), the two endpoint angles are \(\theta\pm\alpha\), \(\alpha=\arccos t\). Implicit differentiation of the radial equation gives chord-length derivative
\[
  \frac{\cos(m(\theta+\alpha))+\cos(m(\theta-\alpha))}
       {\sqrt{1-t^2}} .
\]
Offset \(-t\) replaces \(\theta\) by \(\theta+\pi\), reversing this derivative because \(m\) is odd. Consequently
\[
             E(0,\theta,t)=\frac{4\cos(m\arccos t)}{\sqrt{1-t^2}}.
\]
It has a simple zero at \(t_0\), with derivative \(4m/(1-t_0^2)>0\). The analytic implicit function theorem, uniformly by compactness, now gives a unique near-\(t_0\) solution \(t=t_\epsilon(\theta)\) of \(E=0\) for all azimuths. Local analytic graphs glue by uniqueness on the common interval; this function is \(\pi/m\)-periodic and converges to \(t_0\) in \(C^2\) by joint analyticity on the compact circle.

For small \(|\epsilon|\), \(t_\epsilon>0\) and \(t_\epsilon+t_\epsilon''>0\), so it is the support function of a real-analytic convex body \(L_\epsilon\) of positive curvature (the boundary is \(t_\epsilon n_\theta+t_\epsilon' n_\theta^\perp\)). Its \(\pi\)-periodicity gives \(L_\epsilon=-L_\epsilon\). Choose the perturbation small enough that \(\max t_\epsilon<1-|\epsilon|\); then \(L_\epsilon\subset B_{\max t_\epsilon}\subset\operatorname{int}K_\epsilon\). The two supporting lines parallel to \(n_\theta^\perp\) have offsets \(t_\epsilon(\theta),-t_\epsilon(\theta)\). Their chord lengths are exactly equal because \(E=0\) gives \(D=0\), including at the nodal azimuths. This proves the claimed counterexample. One can use any root \(\alpha_0=(2j+1)\pi/(2m)\in(0,\pi/2)\) in the same argument (the derivative sign may reverse); no fixed inner disk is claimed.