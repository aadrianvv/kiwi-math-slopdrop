# Sharp ambient dimensions for compact nonhomogeneous uniformly distributed measures

Let a nonzero Radon measure \(\mu\) on \(\mathbb R^d\) be **uniformly distributed** if \(\mu(B(x,r))\) depends only on \(r\) for centers \(x\) in its support. It is **homogeneous** if its measure-preserving Euclidean isometries act transitively on its support. These are the conventions of [De Lellis, Definition 10.14 and Questions 10.21–10.23](https://www.math.ias.edu/delellis/sites/math.ias.edu.delellis/files/Delellis_note136_corrected.pdf#page=118), not the more restrictive requirement \(\mu(B(x,r))=cr^k\).

**Theorem.** The least Euclidean ambient dimension admitting a compactly supported, uniformly distributed but nonhomogeneous measure is \(3\). Eight equally weighted atoms suffice. The least such dimension for a nonatomic measure is \(4\). Equal arclength on eight disjoint great circles in \(S^3\) suffices. In either statement, finite total mass can replace compact support: an unbounded support would contain infinitely many pairwise disjoint balls of a fixed radius centered on it, each of the same positive mass.

### 1. Eight points in dimension three

Set \(\phi=(1+\sqrt5)/2\) and
\[
 Z=\{(0,\pm1,\pm\phi)\}\ \cup\ \{(\pm\phi,0,\pm1)\},
\]
where signs in each set are independent. These are eight vertices of the standard icosahedron. They form four antipodal pairs, all on the sphere of squared radius \(R^2=\phi+2\). The absolute inner product between representatives of any two different pairs is \(\phi\): within either coordinate block use \(\phi^2-1=\phi\), and across the two blocks the only shared nonzero coordinate gives \(\pm\phi\). Consequently at each point the squared-distance multiset to \(Z\) is
\[
 (0;\ 4,4,4;\ 4+4\phi,4+4\phi,4+4\phi;\ 4R^2).
\]
Thus equally weighted counting measure satisfies the all-radius equality exactly, regardless of open versus closed balls.

An isometry preserving \(Z\) preserves the graph of squared distance \(4\). The neighbors of \((0,-1,-\phi)\) are \((0,1,-\phi),(-\phi,0,-1),(\phi,0,-1)\); precisely the first vertex is joined to both others, so there are two triangles through \((0,-1,-\phi)\). The neighbors of \((-\phi,0,-1)\) are \((0,-1,-\phi),(0,1,-\phi),(-\phi,0,1)\); only the first two are joined to each other, so there is one triangle through \((-\phi,0,-1)\). This excludes transitivity even by arbitrary distance-preserving permutations of the point set.

### 2. Hopf lifting

For \(v=(v_1,v_2)\) of unit norm in \(\mathbb C^2\), put
\[
 q(v)=\big(2\operatorname{Re}(v_1\overline{v_2}),\,2\operatorname{Im}(v_1\overline{v_2}),\,|v_1|^2-|v_2|^2\big)\in S^2 .
\]
Every \(q\in S^2\) occurs, and the fiber is the circle \(F_v=\{e^{it}v:t\in\mathbb R\}\), since \(q(v)\) determines the rank-one projection \(vv^*\). Direct expansion gives \(q(v)\cdot q(w)=2|\langle v,w\rangle|^2-1\). In particular, the chord distance between base points determines \(a(v,w):=|\langle v,w\rangle|\), strictly monotonically.

For a finite \(A\subset S^2\) take the equal mixture of the normalized arclength measures on its fibers. For **every** center \(x=e^{iu}v\) over \(q(v)\), the squared Euclidean distance to a uniform point on \(F_w\) has the law
\[
 2-2\,a(v,w)\cos\Theta,\qquad \Theta\ \text{uniform on }[0,2\pi].
\]
This holds also for \(a=0\) and for the same fiber; the phase \(u\) and the argument of the inner product only shift the uniform angle. Thus equality of full distance multisets at the points of \(A\) implies that its lift is uniformly distributed at every support center. The converse holds as well: the centered even moments of the mixture are \(2^{2j}\mathbb E[\cos^{2j}\Theta]\) times the moments of \(a(v,w)^2\) for \(w\) a uniformly chosen base fiber. The first factor is positive and the law on \([0,1]\) is determined by all its moments.

Distinct fibers here are disjoint compact circles and, since there are finitely many, they are exactly the connected components of their union. Every ambient isometry preserving it permutes the fibers and preserves their minimum pairwise distances
\[
 \operatorname{dist}(F_v,F_w)^2=2-2a(v,w).
\]
Consequently the induced permutation must preserve all base distances. Apply this to \(A=Z/R\). The triangle obstruction from §1 precludes transitivity on the fibers, hence also on the support of the nonatomic measure. This is a compact one-dimensional example in ambient \(\mathbb R^4\).

### 3. The lower dimensions

Normalize a compactly supported uniformly distributed measure to mass one and translate its barycenter to zero. Equality of the squared-distance laws gives
\(\int|x-y|^2\,d\mu(y)=|x|^2+\int|y|^2\,d\mu(y)\) constant at support centers, so the support lies on a sphere about zero. Radius zero gives a point mass.

In ambient dimension at most two the required homogeneity is already [Kirchheim–Preiss, Proposition 2.4 and Remark 2.5](https://doi.org/10.7146/math.scand.a-14367), also restated precisely as [Laurain–Petrache, Theorem 1.2](https://intlpress.com/api/bgcloud-front/resource/pdf/volume/1806251626254012417-1806251626254012417-302d01297461fa8177886d8a53794949.pdf#page=3). The possible supports are a circle, a regular polygon, or two same-size interlaced regular polygons on one circle, besides the point and two-point cases. A rotation through a polygon's step and reflection exchanging the two polygons in the last case act transitively.

For nonatomic measures in \(\mathbb R^3\), the same barycenter reduction places the support in \(S_R^2\). The Kirchheim–Preiss analytic structure theorem (see [De Lellis, Theorem 10.15](https://www.math.ias.edu/delellis/sites/math.ias.edu.delellis/files/Delellis_note136_corrected.pdf#page=117), and the complete statement as [Nimer, Theorem 1.2](https://arxiv.org/pdf/1608.02604#page=2)) gives a global real-analytic zero set \(V\) as the support, an integer \(k\), and a measure \(c\mathcal H^k|_V\) concentrated on its regular \(k\)-dimensional part. Necessarily \(k=1\) or \(2\); \(k=0\) gives atoms and \(k>2\) cannot give positive mass in the sphere. If \(k=2\), the global defining function vanishes on a positive surface-area subset of \(S_R^2\), so its restriction is identically zero by real analyticity on the connected sphere. The support is then the entire sphere, with constant area measure.

For \(k=1\) homogeneity follows from [Laurain–Petrache, Proposition 1.6](https://intlpress.com/api/bgcloud-front/resource/pdf/volume/1806251626254012417-1806251626254012417-302d01297461fa8177886d8a53794949.pdf#page=4): a bounded example has no line or helix, and its compact circle factor can only be multiplied by a zero-dimensional factor on the orthogonal line. The latter has at most two support points by the sphere constraint. Here is a direct argument for the same compact case from the analytic structure theorem, so that lower-dimensional strata cause no ambiguity.

On a regular arc let \(X(s)\) be a local unit-speed parametrization, with Euclidean curvature \(\kappa\) at \(s=0\). Taylor expansion and \(|X'|=1\) give \(|X(s)-X(0)|^2=s^2-\kappa^2s^4/12+O(s^5)\). The arclength in a small ball at \(X(0)\) is therefore \(2r+\kappa^2r^3/12+O(r^4)\). Equal ball masses imply that \(\kappa\) is constant on all regular arcs. On the sphere the signed geodesic curvature is locally constant, since its square is \(\kappa^2-R^{-2}\). Write \(T=X'\) and \(JT=(X/R)\times T\). Then \((JT)'=-\kappa_gT\), and \(JT+\kappa_gX\) is a fixed nonzero vector. Its dot product with \(X\) is \(\kappa_g R^2\), proving that the arc lies on a round circle. That whole circle belongs to \(V\) by analyticity of the defining function restricted to it. The circles all have radius \(1/\kappa\). Distinct ones intersect in at most two points; finite total arclength therefore allows only finitely many. Since the regular part has full measure, the finite union is the entire support. Distinct circles cannot intersect: two circles through a center would give leading ball mass at least \(4cr\) instead of the \(2cr\) at a regular center.

Let their common circle radius be \(a\). If \(a=R\), any two would be intersecting great circles. Otherwise put \(h=\sqrt{R^2-a^2}>0\), and denote the oriented circle with plane equation \(u\cdot x=h\) by \(C(u)\). When there is more than one circle, subtracting the common same-circle mass from the ball masses shows that the distance to the remaining circles is a constant \(d\) at every center on \(C(u)\): it is the first radius at which the residual ball mass becomes positive. For \(x\in C(u)\),
\[
 \operatorname{dist}(x,C(v))^2=
 2R^2-2\big(h\,v\cdot x+a\sqrt{R^2-(v\cdot x)^2}\big).
\]
For \(v\) not parallel to \(u\), \(v\cdot x\) is a nonconstant sinusoid around \(C(u)\). The function \(hs+a\sqrt{R^2-s^2}\) is strictly concave on \([-R,R]\), so this circle can realize the distance \(d\) at only finitely many \(x\). Hence \(C(-u)\) is present and realizes \(d=2h\). If two different unoriented axes existed, choose their signs so their angle \(0<\alpha\le\pi/2\). Set \(\theta=\arccos(h/R)\). If \(\alpha\le 2\theta\), the two planes intersect the sphere in a common point: the closest point to zero in their intersection has norm \(h/\cos(\alpha/2)\le R\). If \(\alpha>2\theta\), two points of the circles on the joining great circle have chord separation \(2R\sin((\alpha-2\theta)/2)<2R\cos\theta=2h\). Either case is a contradiction. Thus one circle, or two parallel equal circles related by reflection, are the only possibilities; all are homogeneous.

### 4. Priority and scope

[Pham–Tran–Shen, arXiv:2612.00068, Proposition 1.4 and §4](https://arxiv.org/html/2612.00068v1), using a color class from Axenovich's square-lattice coloring, already supply a **periodic, unbounded** nonhomogeneous counting measure in the plane. Thus unrestricted De Lellis Questions 10.21 and 10.23 should not be claimed as new here. The same section identifies an earlier **compact** example in \(\mathbb R^{12}\), implicit in the regular-graph two-distance construction of [Cohn–Elkies–Kumar–Schürmann, §3](https://arxiv.org/abs/0812.2579). That already answers Question 10.22 without a dimension restriction. The assertions here are the sharp compact-support ambient thresholds with explicit witnesses. The compact planar classification and the low-dimensional nonatomic restrictions are credited results/consequences, not claims of priority.

The Kowalski–Preiss light cone and [Nimer's](https://arxiv.org/abs/1608.02604) conical examples address a different, power-law problem, and are unbounded. The compact spherical link of the light cone in dimension four is a pair of parallel \(2\)-spheres and is homogeneous. Nimer's distance-symmetry criterion is an antecedent for using suitable finite distance configurations, not the displayed \(3\)-dimensional nonhomogeneous witness or its Hopf lift. Targeted searches for compact nonhomogeneous measures in global dimensions three and four and for a Hopf-lift construction of such measures did not reveal an exact antecedent for either sharp ambient threshold.
