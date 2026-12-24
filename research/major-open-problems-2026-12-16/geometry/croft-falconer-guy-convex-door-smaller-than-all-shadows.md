# A convex aperture smaller than every orthogonal shadow

Let a convex body \(K\subset\mathbb R^3\) pass by a continuous rigid motion through a bounded convex aperture \(D\) in a plane wall of zero thickness, starting wholly in one open halfspace and ending wholly in the other. Write \(b_*(K)=\min_{n\in S^2}|\operatorname{proj}_{n^\perp}K|\), where all areas are Euclidean. Then
\[
 \boxed{\quad \frac32\ \le\ \sup_{K,D\ {\rm with\ such\ a\ passage}}\frac{b_*(K)}{|D|}\ \le\ 3.\quad}
\]
In particular the aperture can have strictly less area than every plane projection, even for a tetrahedron, a centrally symmetric aperture, a motion consisting only of wall-normal translation and rotation about its normal, and positive clearance from the complement of an open aperture. The exact supremum is not asserted.

This answers the existence question in [Croft–Falconer–Guy, *Unsolved Problems in Geometry* (1991), G5, printed p. 172](https://www.scribd.com/document/722412493/Unsolved-Problems-in-Geometry-Unsolved-Problems-in-Intuitive-Mathematics-1-Hallard-T-Croft-Kenneth-Falconer-Etc-1991-Z-Library), and gives quantitative bounds for its following ratio question. It is not just the previously known failure of shadow containment. [Strang, *The Width of a Chair* (1982)](https://www.jstor.org/stable/2320823) credits Stark's round-door example, explicitly reproduced in [Toussaint (2018), §3](https://doi.org/10.1088/1757-899X/435/1/012043): their leaning square pyramid with base side equal to door diameter \(d\) and height \(d/2+\epsilon\) has an edge-direction triangular projection of area \(d(d/2+\epsilon)/2\), below the door's \(\pi d^2/4\) for the stated small \(\epsilon\). [Bárány–Maehara–Tokushige, Theorem 1 and Problem 1](https://www.renyi.hu/~barany/cikkek/127.pdf#page=4) prove straight translation suffices for triangular apertures and ask a separate minimum-area question for the **regular** tetrahedron. We use a nonregular tetrahedron and do not resolve that question. [Yu's 2021 regular tetrahedron construction](https://math.stackexchange.com/questions/4102164/fitting-a-tetrahedron-through-the-smallest-hole) also considers the opposite midpoint axis and a 90° turn at its square slice, but its displayed aperture area exceeds the known best straight-through area for that regular body. [Maehara–Tokushige, §§3.4, Problems 3–4](https://www.kurims.kyoto-u.ac.jp/~kyodo/kokyuroku/contents/pdf/1641-07.pdf#page=5) likewise distinguish general passage from normal translation for regular simplices. Here the opposite edges make a small angle and the rotation is continuous throughout the traverse.

## 1. The oblique-edge tetrahedron and its aperture

Let \(u=(1,0)\), \(v=(\cos\phi,\sin\phi)\), \(0<\phi<\pi/2\), and take
\[
 K_{H,\phi}=\operatorname{conv}\{(u,H),(-u,H),(v,-H),(-v,-H)\},\qquad H>0.
\]
At height \(H(1-2s)\), \(0\le s\le1\), the section is the Minkowski sum \([-(1-s)u,(1-s)u]+[-sv,sv]\). Put \(A=(1-s)u\), \(B=sv\). Rotate the horizontal coordinate by \(-\arg(A+B)\), a continuous choice, to make the two opposite vertices \(\pm(A+B)\) lie on the horizontal axis. Their horizontal coordinates have magnitude \(|A+B|\le1\). Before and after the crossing interval add short normal translations, keeping these endpoint orientations fixed, so the body starts and finishes strictly in the required open halfspaces. During the crossing translate so the wall cuts the indicated height and use exactly that rotation about the wall normal.

Set \(h=\sin(\phi/2)\), \(c=\cos(\phi/2)\), \(q=1-2s\). The other pair of opposite vertices \(\pm(A-B)\), in the rotated plane coordinates, have one vertex at
\[
 x=\frac{q}{\sqrt{c^2+h^2q^2}},\qquad
 |y|=\frac{(1-q^2)\sin\phi}{2\sqrt{c^2+h^2q^2}}
      =h\,\frac{1-x^2}{\sqrt{1-h^2x^2}} .
\]
The first formula comes from the dot product \((A+B)\cdot(A-B)=q\); the second comes from the planar determinant. Take \(D_h\) to be the lens between these two graphs \(\pm h(1-x^2)/\sqrt{1-h^2x^2}\), over \([-1,1]\). Its upper graph is concave: after dividing its second derivative by the positive factor \(h(1-h^2x^2)^{-5/2}\), the numerator is \(h^2-2+h^2(2h^2-1)x^2<0\). The lens contains all four moving vertices, hence the whole moving wall section. Since the origin lies in its interior, \(\operatorname{int}((1+\eta)D_h)\) for any \(\eta>0\) gives uniform positive clearance. Its area before dilation is
\[
 |D_h|=2h\int_{-1}^1\frac{1-x^2}{\sqrt{1-h^2x^2}}\,dx
       \sim \frac{8h}{3}\quad (h\downarrow0).
\]

## 2. Every orthogonal shadow is large

For two planar segments in one convex set, that set has area at least half the absolute determinant of their displacement vectors. Use the triangles on the first segment with apexes the two endpoints of the second: if the apexes are on opposite sides, add their areas; if they are on the same side, the larger height bounds their height difference. For projected segments use this in \(n^\perp\); the determinant there is the scalar product with \(n\) of the original cross product.

The vertical projection of \(K_{H,\phi}\) is the hull of two crossing segments and has area \(2\sin\phi\). For any unit normal \(n=(n_x,n_y,n_z)\), the two opposite edges give a lower bound \(2\sin\phi\,|n_z|\). The vertical segment between their midpoints, together with each opposite edge in turn, gives the two lower bounds
\[
 2H|n_y|,\qquad 2H|n_y\cos\phi-n_x\sin\phi|.
\]
For a minimizing normal its projected area is at most \(2\sin\phi\). Thus \(|n_y|\le\sin\phi/H\), \(|n_x|\le(1+\cos\phi)/H\), and
\[
 2\sin\phi\sqrt{1-5/H^2}\ \le\ b_*(K_{H,\phi})\ \le\ 2\sin\phi
 \quad (H>\sqrt5).
\]
Since \(2\sin\phi=4hc\), taking \(H\to\infty\) and \(h\downarrow0\) gives ratio \(3/2\) in the limit, also for open apertures by letting the clearance dilation tend to one. For a finite strict example take \(H=10\), \(h=1/10\), and \(\eta=1/100\). The bound \(|D_h|\le 8h/(3c)\) gives a ratio at least \(\tfrac32 (99/100)\sqrt{19/20}(100/101)^2>7/5\) for this positively cleared passage.

## 3. Universal upper bound from one centroid section and one diameter projection

At some time the moving centroid lies in the wall, by continuity and the starting and ending halfspaces. Put \(W\) for the width of the body in the wall-normal direction at that time, and \(a(t)\) for parallel-section area on the support interval \(I\) of length \(W\). Let \(V=|K|_3=\int_I a(t)\,dt\). Under the probability density \(a(t)/V\), the mean \(\bar t\) is the centroid coordinate, and \(\log a(t)\) is concave on the interior by Brunn–Minkowski. Furthermore
\(\int_I (a/V)\log(aW/V)\,dt\ge0\), by the convexity of \(x\log x\) against the uniform probability on \(I\). Jensen with \(\log a\) therefore gives
\[
 |D|\ge a(\bar t)\ge V/W\ge V/L,
\]
where \(L\) is the diameter of \(K\). Endpoint zeros cause no difficulty since \(a\log a\) is integrable on the bounded interval (set \(0\log0=0\)).

Project perpendicular to a diameter segment. On the projected body \(Q\), the length \(\ell(x)\) of the parallel fiber is concave and at the common projection of the two diameter endpoints it equals \(L\). Thus for \(0<s<1\) the superlevel of \(sL\) contains a translate of \((1-s)Q\). Integrating the levels gives \(V\ge L|Q|\int_0^1(1-s)^2\,ds=L|Q|/3\), and so \(b_*(K)\le |Q|\le3|D|\). This part uses no restriction on the passage path except continuity, and the same argument gives the upper bound \(d\) for the hyperplane-shadow/hyperplane-aperture ratio in \(\mathbb R^d\).
