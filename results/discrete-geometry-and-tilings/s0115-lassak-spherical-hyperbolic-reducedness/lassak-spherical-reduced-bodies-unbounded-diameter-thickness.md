# Arbitrarily large diameter-to-thickness ratios for reduced spherical bodies in every \(d\ge3\)

**Theorem.** For every \(d\ge3\), \(A>0\), and \(\eta>0\), there is a reduced spherical convex body \(K\subset S^d\), contained in a geodesic ball of radius \(\eta\), with
\[
           0<\Delta(K)<\pi/2,\qquad
           \operatorname{diam}_{S}(K)>A\,\Delta(K).
\]
Here thickness is the minimum thickness of a containing lune, as in Lassak, and reduced means no proper spherical convex subbody has the same thickness. This answers both clauses of [Lassak’s survey, Problem 6](https://arxiv.org/pdf/2012.13652v3#page=28) (Problem 8 in [the original 2020 preprint](https://arxiv.org/pdf/2012.13652v1#page=25)) affirmatively. Taking \(A>2\) answers [Problem 11](https://arxiv.org/pdf/2012.13652v3#page=41) negatively in all dimensions \(d\ge3\): no ball of radius \(\Delta(K)\) covers this \(K\), even if its center is unconstrained. This complements the independent [positive \(S^2\) case](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/3354ebe13de0c252aa5e91e571d1fe92b492ba41/research/major-open-problems-2026-12-16/geometry/lassak-spherical-reduced-bodies-boundary-centered-cover.md), with the case \(d=1\) immediate for arcs. Together these give the dimension dichotomy for Problem 11.

**Priority.** The Euclidean donor bodies are due to [Lassak, *Arch. Math.* 80 (2003), 553–560](https://doi.org/10.1007/s00013-003-4618-z), specifically [printed pp. 558–559 in his author-uploaded copy](https://www.researchgate.net/publication/227326714_On_the_smallest_disk_containing_a_planar_reduced_convex_body): in each \(d\ge3\) he constructs Euclidean reduced bodies of thickness one and arbitrarily large finite diameter. The survey’s Problem 6 cites that article immediately before the spherical question. In the discussion before Problem 11 the author’s arXiv text gives the correct printed p. 558 but misindexes it as [45] rather than [46]. The 2023 Musielak boundary-cover theorem is for spherical polygons on \(S^2\). Targeted searches for the spherical ratio question and gnomonic-transfer approach did not locate a prior solution. We import the Euclidean theorem, not an assertion that the gnomonic image of a Euclidean reduced body is itself reduced.

## 1. Uniform small-cap comparison over all convex subbodies

For \(\varepsilon>0\), use the gnomonic chart
\[
        F_\varepsilon(x)=\frac{(\varepsilon x,1)}
                              {\sqrt{1+\varepsilon^2|x|^2}} .
\]
It maps Euclidean line segments onto shorter geodesic arcs in the open northern hemisphere; its inverse takes spherical convex subsets there to Euclidean convex subsets. Fix \(R<\infty\), and let \(C\) range over nonempty compact convex subsets of the Euclidean ball of radius \(R\). Write \(h_C(u)=\max_{x\in C}u\cdot x\) and \(w(C)=\min_{|u|=1}[h_C(u)+h_C(-u)]\).

A hemisphere of inward pole \(p=(p_h,p_{d+1})\) contains \(F_\varepsilon(C)\) exactly when \(p_{d+1}\ge \varepsilon h_C(-p_h)\), using the positively homogeneous support function. Thus the boundary of the polar consists of the poles
\[
 p_C(u)=\frac{(u,\varepsilon h_C(-u))}
              {\sqrt{1+\varepsilon^2h_C(-u)^2}},\qquad u\in S^{d-1}.
\]
Indeed equality is precisely the supporting condition; the north pole lies in the polar interior and the south pole is excluded. Its diameter is attained by two boundary poles: at a spherical-distance maximum an interior pole could only be the antipode of its partner, which would then also be on the polar boundary (an antipodal pair forces the primal set onto the common supporting great sphere). Hence for full-dimensional \(C\) the lune formula, and for lower-dimensional \(C\) the natural value zero, give
\[
       \Delta(F_\varepsilon(C))
           =\min_{u,v\in S^{d-1}} d_S(p_C(u),-p_C(v)).                 \tag{1}
\]
For the lower-dimensional case an affine hyperplane containing \(C\) explicitly gives a pair of antipodal boundary poles; equivalently the right side is zero. In particular (1) is continuous in Hausdorff distance on the whole compact set of subbodies, because support functions converge uniformly.

For an opposite pair \(u,-u\), the spherical distance on the right of (1) is
\(\arctan(\varepsilon h_C(-u))+\arctan(\varepsilon h_C(u))\), a nonnegative sum by the width inequality and oddness of \(\arctan\). This gives an upper bound \(\varepsilon w(C)+O_R(\varepsilon^3)\). In particular the minimizing pair in (1) has \(d_S(p_C(u),-p_C(v))=O_R(\varepsilon)\). The horizontal parts of the two poles have norm at least \(1/2\) for small \(\varepsilon\), so normalizing them gives \(|u+v|=O_R(\varepsilon)\). Their unnormalized vertical **sum** satisfies
\[
 \bigl(p_C(u)+p_C(v)\bigr)_{d+1}
  =\varepsilon[h_C(-u)+h_C(-v)]+O_R(\varepsilon^3)
  \ \ge\ \varepsilon w(C)-O_R(\varepsilon^2),
\]
since \(h_C\) is \(R\)-Lipschitz. Spherical distance is at least chord length, hence at least this vertical sum. We have proved the uniform estimates
\[
             \Delta(F_\varepsilon(C))=\varepsilon w(C)+O_R(\varepsilon^2),
       \qquad
             \operatorname{diam}_{S}(F_\varepsilon(C))
                   =\varepsilon\operatorname{diam}_{E}(C)+O_R(\varepsilon^2).
                                                                          \tag{2}
\]
For the second, uniformly for \(|x|\le R\) one has \(F_\varepsilon(x)=(\varepsilon x,1)+O_R(\varepsilon^2)\); compare the chords and then use \(d_S=2\arcsin(\mathrm{chord}/2)\) for these \(O_R(\varepsilon)\) chords.

## 2. First keep thickness, then recover the entire Euclidean donor

Let \(D\) be any Euclidean reduced body with \(w(D)>0\), contained in a ball of radius \(R\) centered at the chart origin. Among all nonempty compact convex \(C\subseteq D\) satisfying \(\Delta(F_\varepsilon(C))=\Delta(F_\varepsilon(D))\), select \(C_\varepsilon\) of minimum Euclidean volume. This class is nonempty and Hausdorff compact by (1) and Blaschke compactness; Euclidean volume is continuous there. The common thickness is positive for small \(\varepsilon\) by (2), so \(C_\varepsilon\) is full-dimensional. Any proper convex subbody of it having the same thickness would have strictly smaller Euclidean volume. Thus \(K_\varepsilon=F_\varepsilon(C_\varepsilon)\) is genuinely reduced on the sphere, since every spherical convex subbody pulls back through the same chart. Monotonicity of thickness follows directly from polarity.

By the uniform estimate in (2), \(w(C_\varepsilon)\to w(D)\). Every subsequential Hausdorff limit \(C_*\subseteq D\) then has \(w(C_*)=w(D)>0\), by continuity of Euclidean minimum width. Euclidean reducedness forces \(C_*=D\). Compactness shows \(C_\varepsilon\to D\) without any uniqueness assumption on the minimizing subbodies. The second half of (2) now gives
\[
                    \frac{\operatorname{diam}_{S}(K_\varepsilon)}
                         {\Delta(K_\varepsilon)}
                      \longrightarrow
                    \frac{\operatorname{diam}_{E}(D)}{w(D)} .
\]
Also \(K_\varepsilon\) lies within angular radius \(\arctan(\varepsilon R)\) of the north pole. Choose Lassak’s donor with \(w(D)=1\) and \(\operatorname{diam}_{E}(D)>A\), then take \(\varepsilon\) sufficiently small. Finally a spherical ball of radius \(r\) has metric diameter at most \(2r\) by the triangle inequality, proving the stated failure without any boundary-center condition.
