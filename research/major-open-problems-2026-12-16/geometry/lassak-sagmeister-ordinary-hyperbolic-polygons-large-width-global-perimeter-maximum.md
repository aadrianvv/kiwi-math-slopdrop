# Ordinary hyperbolic odd-gons reverse their perimeter extremizer at large width

**Theorem.** For every fixed odd \(n=2k+1\ge5\), for all sufficiently large widths \(w\) in curvature \(-1\), the regular ordinary reduced \(n\)-gon is the **unique global perimeter maximum**, up to congruence, among ordinary reduced \(n\)-gons of actual thickness \(w\). Nonregular ordinary competitors exist at each such \(w\) (in fact at every positive \(w\)). Thus [Lassak (2024), §5, p. 336](https://link.springer.com/article/10.1007/s00013-024-02009-6), asking whether all nonregular ordinary reduced \(n\)-gons always have larger perimeter, has a negative answer. [Sagmeister (2025), p. 958, Conjecture 4.3](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/8F7D26C000FF96BDEAB0A0DB4C8050DA/S0008439525000189a.pdf/on-the-perimeter-diameter-and-circumradius-of-ordinary-hyperbolic-reduced-polygons.pdf#page=9) conjectures the universal reverse. The small-width companion proves that the regular polygon is instead the unique global **minimum** for every fixed odd \(n\) and sufficiently small \(w\). Both universal directions are therefore false for every odd \(n\ge5\). No intermediate-width or uniform-in-\(n\) threshold is asserted. For \(n=3\) only the regular reduced triangle is possible (Lassak, Corollary 2).

## 1. The published perimeter and angle inputs

We use [Sagmeister, Lemma 3.4 and Theorem 4.1](https://arxiv.org/html/2410.03666v2#S4), not the strict-convexity assertion of his Theorem 4.2. Here is a direct review of the geometric inputs. For vertices \(v_i\) in positive order let \(t_i\) be their feet on the opposite sides, \(j=i+k+1\) (cyclic indices), and \(p_i\) the crossing of the two altitude chords \(v_i t_i,v_jt_j\). Write \(\varphi_i=\angle(v_i,p_i,t_j)\), the acute angle of the two right triangles \([v_i,p_i,t_j]\), \([v_j,p_i,t_i]\) at \(p_i\). At \(p_i\), set \(b_i=d(p_i,t_i)\), \(b_j=d(p_i,t_j)\) for this pair. The right-triangle formula gives
\[
 b_j=F(b_i),\quad b_i=F(b_j),\qquad
 F(b)=\operatorname{artanh}\big(\cos\varphi_i\,\tanh(w-b)\big).
\]
Since \(|F'(b)|\le\cos\varphi_i<1\), the two values coincide at a unique \(b\) depending just on \(\varphi_i,w\). Put \(t=\tanh w\), \(s=\operatorname{sech}w\). The solution of \(\tanh b=\cos\varphi_i\,\tanh(w-b)\) in \(0<\tanh b<t\) is
\[
 g_w(\varphi_i)
 =\frac{1+\cos\varphi_i-\sqrt{(1+\cos\varphi_i)^2-4t^2\cos\varphi_i}}{2t}.
\]
Indeed the quadratic \(t z^2-(1+\cos\varphi_i)z+t\cos\varphi_i\) is positive at zero and negative at \(t\), so its smaller root is the one in \((0,t)\). Each of the two side legs has length \(p_w(\varphi_i)\) by hyperbolic Pythagoras, where
\[
 \cosh p_w(x)=\frac{\cosh(w-b)}{\cosh b}
 =\frac{1-tg_w(x)}{s}.
\]
Summing legs over all pairs accounts for both pieces of every side. Thus \(\operatorname{perim}(P)=2\sum_i p_w(\varphi_i)\) and for the regular polygon \(\varphi_i=x_0=\pi/n\) by rotation at its center.

For the angle sum, one can verify the butterfly covering directly. For a point off the altitude lines, record its sign on the two sides of each oriented chord \(v_i\to t_i\). The cyclic ordering \(v_i,t_j,t_i,v_j\) makes the equal-sign sectors for chords \(i,j\) exactly the two butterfly triangles inside the polygon: the arcs \(v_i\) to \(t_j\) and \(t_i\) to \(v_j\) are pieces of polygon sides. This is also immediate in the straight-line Klein model by looking at the two wedges at \(p_i\). A point outside every butterfly would have alternating signs along \(i\mapsto i+k+1\), an odd cycle. Hence the closed butterflies cover the polygon. The outside angles of their two right triangles at the polygon vertices split each vertex interior angle into its two pieces along its altitude. Gauss–Bonnet therefore gives \(\sum_i\operatorname{area}(B_i)-\operatorname{area}(P)=2\pi-2\sum_i\varphi_i\), proving \(\sum_i\varphi_i\le\pi\).

## 2. A global supporting tangent at the regular angle

Put \(u=(1-\cos x)/2\) and \(V=u+\sqrt{u^2-2s^2u+s^2}\). The formula above is \(\cosh p_w(x)=V/s\), with a continuous extension to \(x\in[0,\pi]\). It is strictly increasing on \((0,\pi)\) since \(dV/du=1+(u-s^2)/\sqrt{(u-s^2)^2+s^2(1-s^2)}>0\). Moreover
\[
 p_w(x)-w=\log\frac{V+\sqrt{V^2-s^2}}{1+\sqrt{1-s^2}}
 \ \xrightarrow[w\to\infty]{C^2([\delta,\pi])}\ 
 q(x):=\log(1-\cos x)
 \quad\text{for each }\delta>0.
\]
Indeed both square-root arguments are uniformly positive on that interval for small \(s\), and substitution of \(s=0\) gives the displayed \(q\). In particular \(q''(x)=-1/(2\sin^2(x/2))<0\), so \(p_w\) is strictly concave there for all sufficiently large \(w\). This also shows that the published convexity assertion cannot hold in its stated full range.

Fix \(x_0=\pi/n\) and choose \(0<\delta<x_0\) with \(q(\delta)<q(x_0)-x_0q'(x_0)\), possible because \(q(\delta)\to-\infty\). For all sufficiently large \(w\), the tangent \(\ell_w(x)=p_w(x_0)+p_w'(x_0)(x-x_0)\) lies strictly above \(p_w\) on \([\delta,\pi]\setminus\{x_0\}\) by concavity. Its slope is positive, and \(p_w(\delta)<\ell_w(0)\) by the displayed convergence, so it lies strictly above the graph also on \([0,\delta]\) by monotonicity. Consequently
\[
 \tfrac12\operatorname{perim}(P)
 \le n p_w(x_0)+p_w'(x_0)(\sum_i\varphi_i-\pi)
 \le n p_w(x_0).
\]
Equality forces \(\varphi_i=x_0\) for every \(i\). For a fixed thickness chord \(v_i t_i\), its two butterfly intersection points \(p_i,p_{i-k-1}\) then have the same distance from its foot by §1, so are the same point. Coprimality of \(k+1,n\) implies all chords pass through one common interior point with all vertices at distance \(w-b\). All original sides have the same length \(2p_w(x_0)\). Equal consecutive side lengths on this circle, with center inside the polygon, give equal central angles (successive gaps less than \(\pi\)), hence regularity.

## 3. Nonregular ordinary competitors at all fixed widths

At any fixed \(w>0\), choose the circumradius \(R>0\) of the centered regular polygon from \(w=R+h(R)\), \(h(R)=\operatorname{artanh}(\cos(\pi/n)\tanh R)\). These are the opposite distances by the Klein formula; the side midpoints are strict feet and the opposite vertices are uniquely farthest, since the hyperboloid vertices have the same time coordinate and the opposite vertex uniquely minimizes the spatial normal coordinate. For the width lower bound use the companion's vertex-normal-cone lemma, which applies at any \(w\) to equal opposite distances with feet in the side interiors. Thus this regular polygon indeed has thickness \(w\).

Perturb angular coordinates, solving all opposite distances equal to \(w\) using the individual hyperbolic radial lengths as variables. At the regular polygon the radial Jacobian is \(I+\frac12h'(R)(T^k+T^{k+1})\): the derivative in the opposite vertex's radius is one, and symmetry between the two side endpoints gives half the joint variation \(h'(R)\) at each. Since
\[
 h'(R)=\frac{\cos(\pi/n)(1-\tanh^2 R)}{1-\cos^2(\pi/n)\tanh^2 R}<1,
\]
the implicit function theorem again gives solutions for an open neighborhood of angular vectors. Strict feet, convexity and the unique farthest vertices at side supports persist; the exact lower bound over *all* supports follows from the same vertex-normal-cone lemma, so these are ordinary at the original \(w\). Regular shapes of this width form only a three-dimensional hyperbolic isometry orbit (up to finite label choices), whose smooth angular image cannot exhaust the \(n\)-dimensional open set. Hence there are nonregular competitors, which by the strict large-width comparison disprove the universal reverse direction.
