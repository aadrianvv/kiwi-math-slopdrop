# The disk is not a local area maximum among planar reduced bodies

**Theorem.** For every sufficiently small \(\varepsilon>0\) there is a planar reduced convex body \(K_\varepsilon\) of minimum Euclidean width \(1\) such that, for the radius-\(1/2\) disk \(B_{1/2}\),
\[
 d_H(K_\varepsilon,B_{1/2})=O(\varepsilon^2),\qquad
 |K_\varepsilon|=\frac{\pi}{4}+\frac{\varepsilon^3}{24}+O(\varepsilon^4).
\]
In particular no planar body of constant width is a local area maximizer among reduced bodies of the same width.

**Source.** [Kominers (2026), §7](https://arxiv.org/html/2606.28612#S7) asks whether the disk is an area local maximum among reduced bodies and whether a perturbation off the disk can beat \(\pi/4\). His global counterexample to Lassak’s area conjecture is a blunted quarter-disk, not an arbitrarily small perturbation of a disk. We use a single short width gap and explicit curvature ramps near its ends. There is no claim about the maximal area, the quarter-disk’s local behavior, or local instability at a fixed width in curved geometry.

## 1. Support and the thickness certificates

Use a \(\pi\)-periodic width function \(W\) defined on \([-\pi/2,\pi/2]\) by
\[
  W(\theta)=
  \begin{cases}
     \cos\theta/\cos\varepsilon,&|\theta|<\varepsilon,\\
     1,&|\theta|\ge\varepsilon .
  \end{cases}
\]
Put \(\kappa=3/8,\ a=\varepsilon/8,\ b=\tfrac12\tan\varepsilon-a\cos\varepsilon,\ L=b/\kappa\); thus \(b>0\) and \(L=O(\varepsilon)\). Let \(\chi\) be a fixed smooth function on \([0,\pi/2]\) equal to one on \([0,\pi/4]\) and zero on \([\pi/3,\pi/2]\). Define \(g\) for \(0\le\theta\le\pi/2\) by
\[
 g(\theta)=
 \begin{cases}
 a\sin\theta,&0\le\theta\le\varepsilon,\\
 a\sin\varepsilon-b(\theta-\varepsilon)+\tfrac{\kappa}{2}(\theta-\varepsilon)^2,
      &\varepsilon\le\theta\le\varepsilon+L,\\
 (a\sin\varepsilon-b^2/(2\kappa))\,\chi(\theta),
      &\varepsilon+L\le\theta\le\pi/2 .
 \end{cases}
\]
Extend first by oddness to \([-\pi/2,0]\) and then by \(g(\theta+\pi)=-g(\theta)\). The formulas agree at the ends. The ramp has final derivative zero; \(g\) vanishes near the antiperiodic seam. Its only derivative jumps in the fundamental interval are \(-\tfrac12\tan\varepsilon\) at \(+\varepsilon\) and \(+\tfrac12\tan\varepsilon\) at \(-\varepsilon\).

Set \(h=W/2+g\). This is a support function: the planar criterion is positivity of the distribution \(h''+h\). On the gaps it is zero, since there \(W''+W=g''+g=0\). Off their closures the density is \(1/2+g''+g>0\): on the ramps \(|g''|=\kappa<1/2\), elsewhere \(|g''|=O(\varepsilon^2)\), and \(\sup|g|=O(\varepsilon^2)\). The fixed cutoff therefore leaves strict slack. The two jumps of \(W'\) at \(\pm\varepsilon\) are both \(+\tan\varepsilon\). Combined with those of \(g'\), this gives a positive atom \(\tan\varepsilon\) at \(-\varepsilon\) and no atom at \(+\varepsilon\), with the assignments reversed in the antipodal gap. There are no other atoms. Thus \(h=h_{K_\varepsilon}\); since \(\|h-1/2\|_\infty=O(\varepsilon^2)\), \(K_\varepsilon\) is a convex body with the asserted Hausdorff bound. Its width function is exactly \(W\).

To verify reducedness, suppose \(L_0\subseteq K_\varepsilon\) still has width one. On the open sets where \(W=1\), the two support values of \(L_0\) must equal those of \(K_\varepsilon\), since neither can increase and their sum cannot decrease. There \(h\) is differentiable and the corresponding support faces are singletons, so all these contact points belong to \(L_0\). On a gap \(h''+h=0\), hence its contact point \(h(\theta)u_\theta+h'(\theta)u_\theta^\perp\) is constant. At the endpoint without an atom it is the limit of contact points from the adjacent open width-one interval, so it belongs to \(L_0\) as well. Thus \(L_0\) attains \(h\) in every gap and every open width-one interval; by continuity it does so in all directions. Hence \(L_0=K_\varepsilon\).

## 2. Area gain

The support-function area formula (integration by parts including the derivative jumps) and the opposite parities give
\[
 |K_\varepsilon|=\frac18\int_0^{2\pi}(W^2-W'^2)\,d\theta
                    +\frac12\int_0^{2\pi}(g^2-g'^2)\,d\theta.
\]
A gap contributes \(2\tan\varepsilon\) to \(\int(W^2-W'^2)\), in place of its length \(2\varepsilon\). Thus the first term is \(\pi/4+\varepsilon^3/6+O(\varepsilon^5)\). Also \(\int g^2=O(\varepsilon^4)\). By antiperiodicity, \(\frac12\int_0^{2\pi}g'^2=\int_{-\pi/2}^{\pi/2}g'^2\). The central gap contribution is \(2a^2\varepsilon+O(\varepsilon^5)\); each ramp contributes \(b^3/(3\kappa)\) by its linear derivative, and the fixed-cutoff derivative costs \(O(\varepsilon^4)\). Using \(b=(3/8)\varepsilon+O(\varepsilon^3)\), the odd contribution is therefore
\[
 -\left(2(1/8)^2+\frac{2(3/8)^3}{3(3/8)}\right)\varepsilon^3+O(\varepsilon^4)
                  =-\frac18\varepsilon^3+O(\varepsilon^4).
\]
This gives the positive coefficient \(1/24\).

Finally, a noncircular body of constant width one has area strictly less than that of \(B_{1/2}\), by the common perimeter \(\pi\) and planar isoperimetry. Its Minkowski interpolation with the disk has constant width one, is therefore reduced, and for every positive interpolation parameter has strictly larger area than the original body by Brunn–Minkowski. Letting the parameter tend to zero handles all noncircular constant-width bodies; the construction above handles the disk.
