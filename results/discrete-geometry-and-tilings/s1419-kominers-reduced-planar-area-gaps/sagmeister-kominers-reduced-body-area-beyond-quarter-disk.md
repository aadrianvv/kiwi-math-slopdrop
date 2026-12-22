# Reduced bodies exceed the disk and quarter-disk at every sufficiently small thickness on \(S^2\) and \(H^2\)

**Theorem.** For each of the unit-curvature sphere and hyperbolic plane, for every sufficiently small **prescribed** \(w>0\) there is a reduced geodesically convex body \(K_w\) of thickness \(w\) whose intrinsic area exceeds both that of the disk of radius \(w/2\) and that of the quarter-disk of radius \(w\). In fact one can choose its area so that
\[
           \lim_{w\downarrow0}\frac{\operatorname{area}(K_w)}{w^2}
                      =\operatorname{area}_{E}(D)=0.786215\ldots
                      >\frac{\pi}{4},                                 \tag{1}
\]
where \(D\) is the Euclidean reduced body of thickness one from [Kominers, arXiv:2606.28612, §§2–5 and exact certificate Appendix A](https://arxiv.org/html/2606.28612). No claim of optimality or of the inequality for every \(w\) is made.

**Priority and meaning.** This answers the existence issue raised in [Sagmeister (2024), §4 final remark, p. 9](https://arxiv.org/pdf/2403.11360v2#page=9) beyond the hyperbolic quarter-disk, and the spherical/hyperbolic mechanism question in [Kominers, §7](https://arxiv.org/html/2606.28612#S7). Sagmeister's strict area bound is for **ordinary reduced polygons**, and Liu–Chang–Su's theory is likewise about spherical polygons. We use genuine reduced geodesically convex bodies and the same thickness definitions as these sources: minimum lune thickness on the sphere and minimum Lassak width in hyperbolic space. The latter is defined as the minimum over supporting geodesic lines of the maximum distance of a point in the body to that line, equivalent to the distance to the farthest ultraparallel support by [Lassak, *Arch. Math.* (2024), §1 Claim 1](https://link.springer.com/article/10.1007/s00013-024-02009-6), and is monotone under containment [Sagmeister, §2](https://arxiv.org/pdf/2403.11360v2#page=2). We do not claim new Euclidean examples. Searches after the Kominers preprint did not locate the transfer. The method is the same reduced-core construction as in the [spherical diameter companion](../s0115-lassak-spherical-hyperbolic-reducedness/lassak-spherical-reduced-bodies-unbounded-diameter-thickness.md), with a separate width calculation in negative curvature.

## 1. Uniform thickness and area estimates

Use sign \(\kappa=+1\) for the sphere and \(\kappa=-1\) for the curvature-\(-1\) hyperboloid, and consider the scaled projective charts
\[
                 F_\varepsilon(x)=\frac{(\varepsilon x,1)}
                                           {\sqrt{1+\kappa\varepsilon^2|x|^2}} .
\]
They take straight segments to geodesic ones. Fix \(R<\infty\) and allow \(C\) to range over all nonempty compact convex subsets of the Euclidean radius-\(R\) ball. Put \(h_C(u)=\max_{x\in C}u\cdot x\) and \(w_E(C)=\min_{|u|=1}[h_C(u)+h_C(-u)]\).

For the sphere the supporting polar poles are
\[
  p(u)=\frac{(u,\varepsilon h_C(-u))}
              {\sqrt{1+\varepsilon^2 h_C(-u)^2}},\qquad |u|=1 .
\]
The thickness is \(\min_{u,v}d_S(p(u),-p(v))\): it is the supplement of the polar diameter, whose endpoints are supporting (a potential interior maximum would be antipodal; an antipodal polar pair is supporting and occurs only for a lower-dimensional primal set). Opposite directions give at most \(\varepsilon w_E(C)+O_R(\varepsilon^3)\) by the sum of the two latitude angles. Thus a minimizing pair has \(|u+v|=O_R(\varepsilon)\), since the poles have horizontal norms bounded away from zero and they are opposite within chord length \(O_R(\varepsilon)\). The vertical component of \(p(u)+p(v)\) is
\(\varepsilon[h_C(-u)+h_C(-v)]+O_R(\varepsilon^3)\ge \varepsilon w_E(C)-O_R(\varepsilon^2)\). The chord-length bound on distance gives the matching lower estimate.

For the hyperbolic chart write \(\langle (z,t),(z',t')\rangle_L=z\cdot z'-tt'\). The unit inward spacelike normals to all supporting geodesics are
\[
      p(u)=\frac{(u,-\varepsilon h_C(-u))}
                  {\sqrt{1-\varepsilon^2h_C(-u)^2}},\qquad |u|=1 .
\]
The signed distance of \(X\) to this line is \(\operatorname{arsinh}\langle X,p(u)\rangle_L\), by the orthogonal hyperboloid decomposition into \(\cosh(r)\) times its foot plus \(\sinh(r)p(u)\). For \(x\in C\) the argument of \(\operatorname{arsinh}\) is nonnegative and equals
\[
   \frac{\varepsilon(u\cdot x+h_C(-u))}
    {\sqrt{1-\varepsilon^2|x|^2}\sqrt{1-\varepsilon^2h_C(-u)^2}}
       =\varepsilon(u\cdot x+h_C(-u))+O_R(\varepsilon^3).
\]
Taking the maximum over \(x\in C\) and then the minimum over \(u\) gives the promised hyperbolic width estimate. We have, uniformly over all \(C\),
\[
 \Delta_\kappa(F_\varepsilon(C))
          =\varepsilon w_E(C)+O_R(\varepsilon^2)
      \quad\text{(with \(O_R(\varepsilon^3)\) when \(\kappa=-1\)).}       \tag{2}
\]
These formulas extend thickness continuously to lower-dimensional \(C\), with value zero, since there is a containing great circle or geodesic line. They also show continuity in \(\varepsilon\) and Hausdorff continuity in \(C\) by continuous minimization on compact sets and uniform convergence of support functions. Finally, the metric pullback in the chart has radial eigenvalue \(\varepsilon^2/(1+\kappa\varepsilon^2|x|^2)^2\) and tangential eigenvalue \(\varepsilon^2/(1+\kappa\varepsilon^2|x|^2)\), by differentiation. Consequently the area density is
\[
     \frac{\varepsilon^2}{(1+\kappa\varepsilon^2|x|^2)^{3/2}}
                      =\varepsilon^2(1+O_R(\varepsilon^2)).
                                                                         \tag{3}
\]

## 2. Reduced cores and exact prescribed thickness

Take any Euclidean reduced donor \(D\) of thickness one. Fix the chart so \(D\) lies in a radius-\(R\) ball, and let \(g_\kappa(\varepsilon)=\Delta_\kappa(F_\varepsilon(D))\). By (2), \(g_\kappa(\varepsilon)/\varepsilon\to1\), and \(g_\kappa\) is continuous before making any reduced-core selection. For every sufficiently small \(w>0\), the values at \(w/2\) and \(2w\) bracket \(w\); choose some \(\varepsilon\in[w/2,2w]\) with \(g_\kappa(\varepsilon)=w\). Necessarily \(\varepsilon/w\to1\).

Among nonempty compact convex subsets \(C\subseteq D\) satisfying \(\Delta_\kappa(F_\varepsilon(C))=w\), choose one \(C_\varepsilon\) of minimum Euclidean area. This is possible by continuity, Blaschke compactness, and the admissible parent \(D\). It is full-dimensional since the common thickness is positive. Thickness is monotone (by polarity for the sphere and the cited Lassak width property for \(H^2\)); a proper convex subbody of the same thickness would have strictly smaller Euclidean area in this chart. Thus \(K_w=F_\varepsilon(C_\varepsilon)\) is reduced at the **exact** thickness \(w\).

By the uniform estimate (2), \(w_E(C_\varepsilon)\to1\). Every subsequential Hausdorff limit \(C_*\subseteq D\) thus has Euclidean thickness one and is full-dimensional, and Euclidean reducedness forces \(C_*=D\). Compactness proves \(C_\varepsilon\to D\) for arbitrary choices of the minimizers. Euclidean area continuity and the uniform density (3) then give
\(\operatorname{area}_\kappa(K_w)/w^2\to \operatorname{area}_E(D)\). The normalized comparison areas have common limit \(\pi/4\): on the sphere they are \(2\pi(1-\cos(w/2))\) and \(\tfrac{\pi}{2}(1-\cos w)\); on \(H^2\) they are \(2\pi(\cosh(w/2)-1)\) and \(\tfrac{\pi}{2}(\cosh w-1)\). Applying this to the stated Kominers donor proves (1) and the two strict comparisons for all sufficiently small \(w\).
