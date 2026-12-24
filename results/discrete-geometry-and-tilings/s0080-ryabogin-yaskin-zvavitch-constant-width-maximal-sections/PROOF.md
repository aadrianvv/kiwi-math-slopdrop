# Arbitrary convex bodies with constant-width maximal hyperplane sections are balls in every dimension

**Theorem.** Let \(K\subset\mathbb R^d\), \(d\ge3\), be a convex body. In every direction assume at least one maximum-volume parallel hyperplane section of \(K\) has constant width within its own plane. Its width may initially depend on the direction. Then \(K\) is a Euclidean ball. There are no boundary or selection regularity hypotheses.

The [rough three-dimensional theorem](ryabogin-yaskin-zvavitch-maximal-sections-constant-width-no-regularity.md) answers the literal [Ryabogin–Yaskin–Zvavitch §4 Question 6](https://www.math.ualberta.ca/~vladyaskin/papers/RYZ_survey.pdf#page=5), which is asked in \(\mathbb R^3\). This is its natural higher-dimensional extension, not a second answer to a differently stated question. [Montejano (1991)](https://doi.org/10.1007/BF00181407) treats sections through a given fixed point. [Makai–Vrećica–Živaljević](https://www.renyi.hu/~makai/vrzi.pdf#page=5) supply the two-point maximal transversal; no cross-section body convexity theorem in higher dimension is needed.

## 1. Dimension-independent geometry and absolute continuity

Put \(k=d-1\). Here are the dimension checks for §§1–3 of the rough companion, followed by the new curvature calculation. All maximizing parallel sections are translates by equality in the \(k\)-dimensional Brunn–Minkowski inequality; thus they are all of constant width and strictly convex. The maximizing graph is compact by slice semicontinuity and transverse-slice approximation from the proof there. The two-point property in every \(d\ge3\) follows by including \(K\), two balls centered at the two points, and, if needed, repeated balls in the maximal transversal theorem. Alternatively the two open mutually exclusive alternatives on the connected sphere of normals perpendicular to the chord cannot cover it because antipodes exchange them.

There is no supporting maximizer. In the proof of §1 of the companion a supporting maximizer \(F\) now has relative dimension \(k\); a tilted plane cutting its relative interior produces a boundary segment in that section since \(k-1\ge1\). A sequence of nearby tilted maximizers at or above the top height on \(F\) would limit into a proper exposed face of \(F\), of zero \(k\)-volume; the area continuity argument there is dimension independent. For two distinct points of \(\operatorname{relint}F\), take a semicircle from the supporting normal to its negative inside the sphere perpendicular to their chord; the same open-alternative argument gives a transverse maximizer through both, contradicting strict convexity of the section. Now the two-point property excludes every ambient boundary segment. Maximizing heights are unique by strictness in Brunn–Minkowski, and continuous by the compact maximizing graph. A finite cover then gives a uniform ambient inball radius \(\eta>0\) with an inball center on each maximizing plane.

Write \(D_0=\operatorname{diam}K\). For any supporting unit normal \(n\) at \(x\in\partial K\) and any \(y\in K\), use a maximizing plane through \(x,y\), with direction \(V\). For its inball center \(a\), \(n\cdot(x-a)\ge\eta\) and hence \(|P_V n|\ge\eta/D_0\). Within the section of width \(W\), the opposite support point to \(x\) in direction \(\nu=P_Vn/|P_Vn|\) is \(x-W\nu\), since a spanning width chord has length at most the constant width diameter. The section lies in the radius-\(W\) ball about that opposite point. This gives
\[
  n\cdot(x-y)\ge \frac{\eta}{2D_0^2}|x-y|^2.
\]
Applying the bound to two support points with their normals and adding proves that the ambient support point map is Lipschitz on the unit sphere; hence \(h_K\) is \(C^{1,1}\) on compact annuli away from zero.

Use slope coordinates \(z=T+a\cdot x\), \(x,a\in\mathbb R^k\), and \(F(a,T)=|B(a,T)|^{1/k}\) where \(B(a,T)\) is the horizontally projected section. In a transverse patch the supports are
\[
 b(\xi;a,T)=\min_\beta [h_K(\xi-\beta a,\beta)-\beta T],\qquad |\xi|=1.
\]
Uniform ambient inballs around points of nearby planes bound the minimizing \(\beta\)'s; the support of the slice is attained as in the companion and varies uniformly Lipschitz in the parameters. The companion's support midpoint estimate (3) uses exactly the above \(C^{1,1}\) bound, the trial \(\beta_i=\bar\beta+\kappa(T_i-\bar T)\) at the endpoints, cancellation of their linear increments, and the negative \(-\kappa\,\overline{(T_i-\bar T)^2}\) in the average. None uses the planar dimension. The same Minkowski inclusions and Brunn–Minkowski yield, at parameter midpoints,
\[
 F(\bar a,\bar T)\ge \tfrac12\sum_{i=1}^{2}F(a_i,T_i)+c|T_1-T_2|^2-C|a_1-a_2|^2.
\]
For this step, enlarging a section with a uniform projected inball by a ball of radius \(\delta\) increases its \(k\)-volume to the \(1/k\) power by at most \(C'\delta\), by inclusion in a \((1+\delta/r)\) dilate about its inball center.

**No cross-section body theorem is needed:** take the two endpoint heights to be the maximizing ones and upper-bound the midpoint slice by \(F_*(\bar a)=\max_T F(\bar a,T)\). This directly proves semiconcavity of \(F_*(a)\) on a small convex slope patch, since \(F_*(a)-4C|a|^2\) is midpoint concave and continuous. It also bounds the square of the height increment by a constant times \(|a_1-a_2|^2\) plus the midpoint excess of this concave function (with adjusted constants). Along each compact slope line its negative second derivative is a finite positive measure \(\mu\), and on an interval \(J\) its midpoint excess is bounded by \(|J|\mu(J)\). Thus \(|\Delta T|^2\le C''(|J|^2+|J|\mu(J))\), and summation over disjoint-interior intervals and Cauchy–Schwarz give absolute continuity along each compact slope line. The true height \(t=T/\sqrt{1+|a|^2}\) and true section width \(W\) have the same linewise absolute continuity, using the uniform Lipschitz support formulas with smoothly transported unit directions for \(W\). At almost every parameter all \(k\) two-sided coordinate derivatives of \(t,W\) exist and give tangent vectors \(p,v\), respectively, at the unit normal \(u\). These are just the coordinate derivative representatives, not an assumed total derivative.

## 2. First variation and stationary surface-area measure

Fix such a parameter. On \(S^{k-1}\) in \(u^\perp\) put \(r=W/2\), let \(b=r+g\) be the sectional support, and let \(f=g-p\cdot\nu\), with \(g,f\) odd. The constant-width section has \(C^{1,1}\) support: the opposite-support ball inequality used above, now entirely in the section, proves Lipschitz continuity of its support point map. In particular its two support points are \(w_\pm=g\nu+\nabla_Sg\pm r\nu\). For measurable supporting slopes \(q_\pm\) at these two points, let \(q_e=(q_++q_-)/2\) and \(q_o=(q_+-q_-)/2\) under the antipodal identification. Uniform transversality bounds all slopes.

Apply the min/max envelope in §3 of the rough companion to the sum of the two opposite supports, in each of the \(k\) slope-coordinate directions. The in-plane infinitesimal skew rotation pairs against \(w_+-w_-=2r\nu\) and so cancels, just as in dimension three. The two-sided derivative of the sum forces *all* independent active choices to give the same answer. The vector identities are therefore
\[
 v=2q_e(f\nu+\nabla_S f)+2r q_o\nu,\qquad
 H=v\cdot\nu=2q_e f+2r q_o,\qquad
 \nabla_S H=2q_e\nabla_S f.                     \tag{1}
\]
Stationarity of the section volume gives
\[
 \int_{S^{k-1}}q(\nu)\,dS_B(\nu)=0.            \tag{2}
\]
Indeed at a surface-almost-everywhere regular point of the section its normal \(\nu\) is unique, and all ambient normals project to positive multiples of it. Varying just its lifting slope in the two-sided identity shows it is unique unless that point is \(p\); the latter is one point, null for surface measure. The radial endpoints in a transverse parallel motion are uniformly Lipschitz in height, by an interior ball and the active support inequalities (or concavity of each radial endpoint in height). Their derivatives at these regular points are \(-q/(\nu\cdot\vartheta)\) in unit radial direction \(\vartheta\). Differentiate the polar volume formula with the uniform bound and use \(dS=\rho^{k-1}d\vartheta/(\nu\cdot\vartheta)\) on the section boundary. The derivative is \(-\int q\,dS_B\), hence (2) at the interior maximum.

For clarity the sectional surface-area measure has density \(\det R(\nu)\) relative to spherical area, with \(R=\nabla_S^2 b+b\,I\) a.e. This holds even where some radii vanish: the Lipschitz map \(\nu\mapsto b\nu+\nabla_Sb\) has tangent differential \(R\); the area formula counts each sectional boundary point exactly once except singular points of zero surface measure (regular points have a unique normal). The matrices \(R\) are positive semidefinite a.e. by convexity, and the antipodal matrices, with identified tangent coordinates, are \(rI\pm(\nabla_S^2f+fI)\). Also \(\int \nu\,dS_B(\nu)=0\) by the boundary divergence theorem on the sectional convex body.

## 3. Higher-dimensional curvature sign

The three-dimensional fluctuation of width is excluded in the rough companion. Suppose \(k\ge3\) and \(v\ne0\) in (1). Choose polar angle \(\theta\) from \(v/|v|\) and write \(H=A\cos\theta\), \(A>0\). Then \(q_e\ne0\) off the poles and \(\nabla_Sf\) is parallel to \(\nabla_S H\). The latitudes \(S^{k-2}\) are connected, so \(f=f(\theta)\) is rotationally symmetric. Its parity is \(f(\pi-\theta)=-f(\theta)\). The meridional and transverse latitude shifts of the radii of curvature are
\[
 D=f+f_{\theta\theta},\qquad L=f+\cot\theta\,f_\theta
\]
(the latter with multiplicity \(k-2\)); the spherical Hessian on the latitude directions is \(f_\theta\cot\theta\). Thus the antipodal surface-area densities are
\[
 M_+=(r+D)(r+L)^{k-2},\qquad M_-=(r-D)(r-L)^{k-2}.
\]
In particular \(|D|,|L|\le r\) a.e., and \(L\) is continuous on the open polar interval. By (1), \(q_e=H_\theta/(2f_\theta)\) is continuous and never zero there and therefore has one strict sign. This also follows for all nonpolar sphere points even if the slopes were initially chosen merely measurably.

Pair (2) at antipodes. The first-moment balance gives \(\int H(M_+-M_-)=0\), so use \(q_o=(H-2q_e f)/(2r)\) to obtain
\[
 0=\int q_e[(1-f/r)M_++(1+f/r)M_-].
\]
Since \(q_e(L-f)=\cot\theta\,H_\theta/2=-H/2\), the same balance allows \(L\) in place of \(f\):
\[
 0=\int q_e[(1-L/r)M_++(1+L/r)M_-].           \tag{3}
\]
The bracket is everywhere nonnegative a.e. and strictly positive a.e. on any belt where \(|L|<r\): there both transverse-radius factors are positive and \(r+D,r-D\) cannot both vanish. Such a belt is present by continuity, since \(L(\pi/2)=f(\pi/2)=0\) by antipodality. Thus (3) contradicts the strict sign of \(q_e\).

The linewise absolute continuity, Fubini, and continuity imply that \(W\) is constant on a slope patch when its partial derivatives vanish a.e.; overlapping patches give a single width on the entire sphere. Finally the dimension-independent common-width argument in the companion applies: every pair is in a maximizing section so \(\operatorname{diam}K\le W\), whereas every directional width is at least \(W\). Then every maximizing section equals its parallel projection after translating into the orthogonal plane, and every ambient support point \(x(\nu)\) lies in every such plane perpendicular to \(u\perp\nu\). Hence \(x(\nu_1)-x(\nu_2)\in\operatorname{span}(\nu_1,\nu_2)\). Testing basis normals determines one center \(c\) with \(x(\nu)-c\parallel \nu\) for all \(\nu\); consequently the spherical gradient of \(h_K-c\cdot\nu\) vanishes and its constant is \(W/2\). This proves the claimed ball characterization.
