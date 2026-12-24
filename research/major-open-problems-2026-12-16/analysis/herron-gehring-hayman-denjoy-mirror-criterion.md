# Mirror pairs characterize unrestricted Gehring–Hayman comparison in planar doubles

Draft, 18 December 2026. For a hyperbolic plane domain \(\Omega\) let \(G(\Omega)\) be the infimum of the Euclidean Gehring–Hayman constants for **every globally shortest** Poincaré geodesic and every rectifiable competitor with the same endpoints, without any homotopy constraint. Let \(\Omega\) be invariant under complex conjugation and suppose its upper half \(\Omega^+=\Omega\cap\{\Im z>0\}\) is simply connected. Put \(A=\Omega\cap\mathbb R\), and let \(d^+\) be the inner Euclidean length distance on \(\Omega^+\cup A\). The domain is connected and nonempty, so \(A\ne\varnothing\); equivalence below is not a comparison between different components. This class includes every Denjoy domain \(\mathbb C\setminus E\) with \(E\subset\mathbb R\) closed, connected complement, and hyperbolic type, and their diameter-slit disk analogues.

**Theorem.** The following conditions are equivalent, with absolute linear quantitative control of the constants.
1. \(G(\Omega)<\infty\).
2. The same comparison holds just for mirror endpoint pairs \(z,\bar z\), for \(z\in\Omega^+\).
3. Develop the upper side isometrically for the ambient Poincaré metric into a convex subset \(C\) of \(\mathbb H^2\), with each component of \(A\) corresponding to one complete boundary geodesic. For every \(z\in\Omega^+\), and for **each** geodesic wall closest to its developed point, let \(t\in A\) be the inverse image of its perpendicular foot. There is a constant \(M\) such that
   \[
   d^+(z,t)\le M\,d^+(z,A).
   \tag{1}
   \]

In particular (1) is a one-point distance-and-projection test, not a comparison for all pairs or between arcs. For Denjoy domains and diameter-slit disks one can replace both \(d^+\)'s in (1) by ordinary Euclidean distance. In these cases, or in general with the indicated length metric, \(M\le G(\Omega)\le C_0[\,C_0+2M(C_0+1)\,]\) for a universal \(C_0\ge1\).

This addresses the class of reflection doubles with a simply connected side in [Herron's Pondicherry (2006) Problem 2(b), printed p. 273](https://www.math.utu.fi/projects/pondicherry/pondy06_openprob.pdf#page=1). It does not characterize every nonsimply connected plane domain, or provide a criterion expressed only in terms of elementary interval widths. The standard Denjoy development and related classifications of *Gromov hyperbolicity*, a different condition, already appear in [Álvarez–Portilla–Rodríguez–Tourís (2006), §§3, 5](https://e-archivo.uc3m.es/rest/api/core/bitstreams/991171e2-6dc9-4f69-9a3a-bb03a7067680/content#page=5) and [Hästö–Portilla–Rodríguez–Tourís, §3, especially Lemma 3.13](https://www.problemsolving.fi/pp/DENJOY41.pdf#page=6). [Rodríguez–Sigarreta (2012), Theorems 4.2, 4.5](https://doi.org/10.1017/S0013091509000686) compare certain one-sided arcs to geodesics in the hyperbolic metric. Those results do not give the unrestricted Euclidean comparison below; the crucial new step is the exact conversion of an arbitrary winning crossing into a mirror winning crossing at the **same point**. We found no exact prior for that conversion or criterion in targeted searches.

## 1. Uniform Euclidean comparison on one side

A globally shortest hyperbolic geodesic is smooth. Any intersection with \(A\) is transverse unless it runs in the real line: a tangent geodesic is fixed locally by reflection by uniqueness with given initial velocity, and hence stays on that fixed geodesic for its whole connected extent. If a nonreal geodesic has two crossings, reflecting its excursion between successive crossings gives an equal-length path with a transverse interior corner, which is incompatible with minimality. This argument also applies to an excursion starting or ending at a real endpoint as long as the other crossing is interior. Thus opposite open-half endpoints have exactly one crossing; same-side endpoints admit no excursions across the line; with both endpoints real the path is either real or lies on one closed side. These arguments apply to **all** tied minimizing geodesics, not just one selection.

Here is an absolute constant \(C_0\) for
\[
\ell_{\mathrm E}(\gamma)\le C_0d^+(p,q)
\tag{2}
\]
whenever a globally shortest geodesic \(\gamma\) stays in the closed upper side, with endpoints \(p,q\) there. Define the boundary-distance function \(b(x)=\operatorname{dist}(x,\mathbb C\setminus\Omega)\) for real \(x\) (zero on excluded points), and adjoin the open collar \(|y|<b(x)/2\) to \(\Omega^+\), obtaining \(V\subset\Omega\). In each collar column the affine interpolation of \(y\) and \(\max(y,b(x)/4)\) stays in \(V\); elsewhere it is the identity. The terminal map takes \(V\) into \(\Omega^+\). This proves \(V\) is connected and simply connected. For \(p\in\Omega^+\cup A\), if \(u-iv\in\Omega\setminus V\) then \(v\ge b(u)/2\) and \(|p-u|\le |p-(u-iv)|\), so
\[
\delta_\Omega(p)\le |p-u|+b(u)\le3|p-(u-iv)|.
\]
Consequently \(\delta_V(p)\ge\delta_\Omega(p)/3\) along the entire closed upper side. Since \(k_\Omega\le k_V\), [Buckley–Herron, Theorem A](https://arxiv.org/pdf/1704.07193#page=2), applied on every subsegment, now makes \(\gamma\) a uniformly quasihyperbolic length-quasigeodesic in \(V\).

In a simply connected plane domain a \(k\)-length-quasigeodesic with fixed constant has Euclidean length at most a uniform multiple of any rectifiable competitor. For clarity, Koebe's theorem makes its hyperbolic length-quasigeodesic constant uniform and compares \(d\ell_{\rm E}\) to \(\delta_V\,d\ell_h\). By the Morse lemma the path stays within hyperbolic distance \(R\) of the hyperbolic geodesic \(\eta\) with the same endpoints. If \(\ell_h(\eta)\ge1\), partition \(\eta\) into intervals of hyperbolic length in \([1/2,1]\). The quasigeodesic has \(O(1)\) hyperbolic length among the points projecting nearest to each interval, by applying its length bound between first and last visits (or their limits), since those points are at hyperbolic diameter at most \(2R+1\). On that part \(\delta_V\) is comparable to its value anywhere in the interval, because \(|\log\delta_V|\) differences are at most \(k_V\)-distance, which is at most a universal multiple of \(h_V\)-distance. Summing gives \(\ell_{\rm E}(\gamma)\lesssim\ell_{\rm E}(\eta)\). If \(\ell_h(\eta)<1\), the same conclusion follows from the total hyperbolic quasigeodesic length bound and comparability of \(\delta_V\) throughout both arcs. Classical Gehring–Hayman in \(V\) now compares \(\eta\) with every competitor in the closed upper side. This proves (2), including real endpoints. The analogous lower-side assertion follows by reflection. In the halfplane and half-disk cases, straight chords, or upward translations for two real endpoints with vertical end connectors, show \(d^+(p,q)=|p-q|\).

## 2. Choosing a gate and converting the crossing to a mirror pair

Take a universal Poincaré cover \(\pi:\mathbb H^2\to\Omega\) and a single component \(C\) of \(\pi^{-1}(\Omega^+)\). Since \(\Omega^+\) is simply connected, \(\pi|_C\) is a bijective local isometry for the ambient Poincaré metric. Every inverse image of a real interval in \(A\) is a disjoint complete geodesic. Indeed the real line is locally geodesic where it is fixed by reflection, and its interval lifts cannot end in the covering plane: a limit would project to an interior point of \(\Omega\), whereas the original interval ends outside \(\Omega\) or tends to infinity. Equivalently use completeness of the ambient hyperbolic metric. These lifted lines are locally finite since a covering chart about any point has at most one real arc locally. The components of their complement are convex: any two points of a component lie on the same side of each line, and their hyperbolic segment stays in those open halfplanes. Thus \(C\) is convex. In an evenly covered half-disk based at any \(t\in A\), its upper half has a unique inverse in \(C\). Continuation along a component \(A_j\) of \(A\) proves exactly one corresponding wall \(\ell_j\) is incident to \(C\), and \(\pi|\ell_j:\ell_j\to A_j\) is bijective. Reflection \(R_j\) in \(\ell_j\) projects to complex conjugation: lift that involution at a point of the line; its lift is the orientation-reversing isometry fixing this geodesic pointwise.

Use the unit future hyperboloid with Lorentz product \(\langle\ ,\ \rangle_L\). Let \(n_j\) be the outward unit spacelike normal of \(\ell_j\), and write
\[
a_j(X)=-\langle X,n_j\rangle_L=\sinh d_{\mathbb H^2}(X,\ell_j)>0,\qquad X\in C.
\]
For physical endpoints \(x,\bar y\) with \(x,y\in\Omega^+\), let \(X,Y\in C\) be their upper lifts. By the one-crossing property, each globally minimizing path lifts to the unique geodesic from \(X\) to \(R_jY\) for its first and only gate \(j\). Conversely each such pair of lifts is a legitimate competitor; the segment really runs in the two closed tiles, by convexity and their shared complete wall. Lorentz reflection gives
\[
\cosh d_{\mathbb H^2}(X,R_jY)
=-\langle X,R_jY\rangle_L
=\cosh d_{\mathbb H^2}(X,Y)+2 a_j(X)a_j(Y).
\tag{3}
\]
Hence the global minimizing gates are exactly the minimizers of \(a_j(X)a_j(Y)\). No finiteness of the family is required; attainment follows from existence of a globally shortest path in the complete Poincaré metric. Taking \(Y=X\) shows that each mirror geodesic is the perpendicular to a closest wall followed by its reflection, and conversely every such perpendicular yields a minimizing mirror geodesic, including ties.

Now fix any minimizing gate \(j\) in (3). Set \(a=a_j(X)\), \(b=a_j(Y)\), \(U=bX+aY\), and normalize \(Z=U/\sqrt{-\langle U,U\rangle_L}\). The normalization puts \(Z\) on the hyperbolic segment \(XY\). For each gate \(i\),
\[
\frac{a_i(Z)}{a_j(Z)}
=\frac12\left(\frac{a_i(X)}a+\frac{a_i(Y)}b\right)
\ \ge\
\sqrt{\frac{a_i(X)a_i(Y)}{ab}}\ \ge\ 1.
\tag{4}
\]
Thus \(j\) is a closest wall to \(Z\). Moreover \(bX+aR_jY=U+2abn_j\) is exactly the Lorentz orthogonal projection of \(U\) to \(n_j^\perp\), since \(\langle U,n_j\rangle_L=-2ab\). Its unit normalization is both the intersection of the segment \(X R_jY\) with \(\ell_j\) and the perpendicular foot from \(Z\). The original \(x,\bar y\) crossing point in \(\Omega\) is therefore **the same point \(t\)** as the mirror crossing for \(z=\pi(Z)\).

For explicit evaluation in the upper halfplane model of the cover, a wall with finite ideal endpoints \(\alpha<\beta\) maps to \(i(0,\infty)\) under \(T(W)=(W-\alpha)/(\beta-W)\). At an upper lift \(W\),
\[
a_j(W)=\frac{|\Re T(W)|}{\Im T(W)},\qquad
\mathrm{foot}_j(W)=T^{-1}(i|T(W)|).
\]
For a vertical wall the same formulas use the real translation sending it to the imaginary axis. Thus evaluation of the premise of (1) only needs a single developed point and the walls incident to \(C\). The winning regions \(a_j\le a_i\) for all \(i\) are convex in the Klein model because the shared normalizing factor cancels in these linear inequalities.

## 3. Quantitative transfer and the examples

For an opposite pair \((x,\bar y)\), the Euclidean inner length distance in \(\Omega\) is
\[
D=\inf_{s\in A}\bigl(d^+(x,s)+d^+(y,s)\bigr).
\tag{5}
\]
For the lower bound, subdivide a competitor at any real crossing and fold each portion to the upper side: folding is Euclidean 1-Lipschitz. For the converse concatenate two upper competitors after reflecting the second. In particular the mirror distance is \(2d^+(z,A)\). A minimizing mirror path crossing \(t\) has Euclidean length between \(2d^+(z,t)\) and \(2C_0d^+(z,t)\), by (2). This proves necessity of (1) and its equivalence to the mirror tests.

For a general minimizing opposite path use \(z,t\) given by (4). Its associated upper \(x\)-to-\(y\) segment through \(z\) is a globally minimizing same-side hyperbolic geodesic: there exists a same-side minimizer by folding, and the lift within the unique upper tile forces the unique segment \(XY\). Thus by (2) and (5),
\[
d^+(x,z)+d^+(y,z)\le C_0d^+(x,y)\le C_0D,\qquad
d^+(z,A)\le (C_0+1)D .
\]
The first inequality sums the Euclidean lengths of its two subarcs; the second follows by taking an almost minimizing \(s\) in (5). Consequently
\[
\ell_{\rm E}(\gamma)\le C_0[d^+(x,t)+d^+(y,t)]
 \le C_0[\,C_0+2M(C_0+1)\,]D .
\]
Same-side endpoints and endpoints on \(A\) were already covered by (2) and folding, with pure real geodesics even shorter. This proves the theorem.

**Periodic positive examples, uniformly in gap width.** For any \(0<a<1/2\), set \(\Omega_a=\mathbb C\setminus\bigcup_{k\in\mathbb Z}[k+a,k+1-a]\). Then \(G(\Omega_a)\le C\) with one absolute \(C\), independent of \(a\). To check just the mirror pairs, note that each vertical line \(\Re z=k+1/2\) is a reflection axis. If the endpoint abscissa is strictly between adjacent axes, no globally shortest mirror path exits that strip, by reflecting the excursion and producing a corner. If it lies on an axis, the path cannot run on the axis since it joins opposite sides of the deleted real line. An interior visit to the axis would allow reflection of the initial excursion and again create a corner. It therefore stays on one chosen side and cannot pass the next axis there. Tangencies in these arguments would force the path onto the axis by the local geodesic uniqueness already used. The resulting strip for each minimizer has only the central gate \((k-a,k+a)\), one of the nearest Euclidean gates to the endpoints. Fill in the other gates with the two deleted real rays to form the simply connected subdomain \(W=\mathbb C\setminus((-\infty,k-a]\cup[k+a,\infty))\). Within the strip \(\delta_W=\delta_{\Omega_a}\): for a real abscissa outside the gate the projection is on the deleted line, and within it the closest real boundary is a gate endpoint. Buckley–Herron Theorem A and \(k_{\Omega_a}\le k_W\) show that the mirror path is a uniformly \(k_W\)-length-quasigeodesic. The simply connected comparison in §1 compares it to two straight segments through arbitrary points of the chosen gate, giving the absolute mirror bound. Finally the theorem just proved gives the stated full bound. In contrast these domains are not Gromov-hyperbolic for either metric, by [Hästö–Lindén–Portilla–Rodríguez–Tourís, Corollary 1.3](https://arxiv.org/pdf/0806.0097#page=3).

**A single bounded uniformly perfect negative example.** In the unit disk delete the diameter except for \(J=(1/2,3/5)\) and \(I_n=(x_n-\epsilon_n,x_n+\epsilon_n)\) with \(x_n=2^{-n-2}\), \(\epsilon_n=e^{-n^3-20}\) and \(n\ge1\). Write \(r_n=x_n^2=2^{-2n-4}\), \(p_n=x_n+i r_n\). The straight path to \(\bar p_n\) has Euclidean length \(2r_n\). Any path to its own gate from \(p_n\) has quasihyperbolic length at least \(\log(r_n/\epsilon_n)\): the endpoint boundary distance is at most \(\epsilon_n\) whereas the starting distance is at least \(r_n\), and \(\log\delta\) is 1-Lipschitz in \(k\). But one can join \(p_n\) to \(\bar p_n\) in \(k\)-length \(O(n)\) by going vertically to height \(1/8\), horizontally above the midpoint of \(J\), then vertically through \(J\) and reflecting. On the first leg \(\delta_\Omega\ge\Im z\), and the other upper legs have boundary distance bounded below absolutely. By Buckley–Herron no globally minimizing hyperbolic geodesic can use \(I_n\) for large \(n\). All other gates are horizontally at distance at least \(x_n/4\), so the Euclidean stretch tends to infinity.

For uniform perfection note that the real gaps in this example have pairwise separation at least the larger of their lengths, by the chosen scales and the placement of \(J\). For \(x\) on the deleted diameter and \(0<r\le2\), if \([x-r,x+r]\subset[-1,1]\) and the Euclidean annulus of radii \(r/4,r\) about \(x\) avoided the boundary, the two real outer intervals of length \(3r/4\) would be contained in distinct gaps with separation at most \(r/2\), impossible. If either endpoint \(\pm1\) lies within radius \(r\), it works when its distance is at least \(r/4\); otherwise follow the unit circle from that endpoint to a point at distance \(r/2\) by continuity. Points on the unit circle itself have the needed boundary point by continuity on the circle. This proves uniform perfection with absolute constants. The unbounded plane domain with the same gates has the same negative conclusion and the same annulus proof without the circle. The fixed example and the periodic one illustrate opposite behavior within Denjoy geometry; neither is a claim of an exhaustive classification by raw gap sizes.