# Cones at one fixed boundary apex characterize ellipsoids

**Status.** Independently checked within the project; not externally refereed. This supplies the boundary case of the corrected Morales-Amaya conjecture; the separate fixed-interior-apex result supplies its other case. It is not a result about the additional stereographic map condition.

**Theorem.** Let \(K\subset\mathbb R^d\) be a convex body, \(d\ge3\), with \(o\in\partial K\). For each unit vector \(v\) with \(v\cdot(x-o)>0\) for some \(x\in\operatorname{int}K\), assume that for every sufficiently small \(t>0\) the cone from \(o\) over the section \(K\cap\{x:v\cdot(x-o)=t\}\) is invariant under some orthogonal involution about \(o\) which fixes a line and negates its perpendicular. Then \(K\) is an ellipsoid. The cut thresholds can depend on \(v\). No regularity at \(o\) is assumed. Conversely every ellipsoid has the indicated symmetry for every apex and every hyperplane cut through the interior which avoids the apex.

In dimension three the involution is exactly the rotation by \(\pi\) in [Morales-Amaya, arXiv:2604.06553v1, Conjecture 1 and §2](https://arxiv.org/html/2604.06553v1). The conjecture as printed specifies an ellipsoid of revolution, and Theorem 5 there claims a body of revolution for a regular boundary apex. A triaxial ellipsoid at any apex is a counterexample to both restrictions. Here the sharp conclusion for the symmetric-cone premise is an arbitrary ellipsoid.

## 1. A tangent cone whose every cut is axial

Translate \(o\) to zero and put \(T=\overline{\bigcup_{\lambda>0}\lambda K}\). This is a full-dimensional proper closed convex cone. Every ray in \(\operatorname{int}T\) contains some interior point of \(K\), and all nearer nonzero points of that ray are also interior. Indeed the convex cone \(\bigcup_{\lambda>0}\lambda K\) has interior equal to that of its closure (a small simplex around an interior point can be approximated by points from the cone). For \(x\) in this interior, subtract a sufficiently small positive multiple of some \(p\in\operatorname{int}K\) and remain in the cone. Adding that multiple back shows \(x\in\lambda\operatorname{int}K\) for some \(\lambda>0\).

If \(v\cdot x\) assumes both signs on \(\operatorname{int}T\), put
\[
 S_v=T\cap\{x:v\cdot x\ge0\}.
\]
The spherical links of the cones over \(K\cap\{v\cdot x=t\}\) converge in Hausdorff distance as \(t\downarrow0\) to \(S_v\cap\mathbb S^{d-1}\). They are contained in this set, and each ray through \(\operatorname{int}T\) of positive \(v\)-height eventually belongs to all the links, by the preceding observation. Those rays are dense in the limiting link, using convex combinations with one point of the interior of \(S_v\). Compactness of unit axial vectors now shows that \(S_v\) itself has an axial symmetry.

We prove that \(T\) is a halfspace. Suppose not. Its dual has two linearly independent vectors, by convex separation and biduality (a nonzero dual spanned by one vector would be a ray, as \(T\) is full dimensional). Hence we can find \(h\) outside \(T\cup(-T)\), by taking strictly opposite signs against those two dual vectors. The line through any interior point of \(T\) in direction \(h\) exits \(T\) at finite endpoints \(x,y\) on both sides; otherwise closedness and conical rescaling give \(h\) or \(-h\) in \(T\). The endpoints are independent because the line does not pass through zero, and the open segment between them is interior. Fix \(z\in\operatorname{int}T\) outside \(\operatorname{span}(x,y)\), possible in \(d\ge3\). Then
\[
 \mathcal O=\{v\in\mathbb S^{d-1}:v\cdot x>0,\ v\cdot y>0,\ v\cdot z<0\}
\tag{1}
\]
is open nonempty, by assigning prescribed signs to the three independent vectors. Each \(v\) here assumes both signs on the interior of \(T\).

The new facet \(E_v=S_v\cap v^\perp\) has dimension \(d-1\) because \(v^\perp\) meets \(\operatorname{int}T\). If an axial symmetry of \(S_v\) preserves this facet, it fixes the inward unit normal \(v\) (not \(-v\), as \(S_v\) has interior). It then acts as \(-I\) on \(v^\perp\), so \(E_v\) must be a linear subspace, necessarily all of \(v^\perp\). This would put a hyperplane inside \(T\), which forces a proper full-dimensional convex cone to be a halfspace: addition of that hyperplane to any vector outside it in \(T\) fills one halfspace. This is excluded.

Thus the symmetry takes \(E_v\) to a distinct facet of \(S_v\). Its relative interior contains a point with positive \(v\)-height, so the inward unit normal \(u\) of this facet also supports \(T\). If some point of \(T\) violated that support inequality, a sufficiently short segment to it from the relative interior point would violate it within \(S_v\). The face of \(T\) with normal \(u\) contains this facet and has dimension \(d-1\). There are at most countably many such normals: the relative interior of each facet is a disjoint open patch in \(\partial T\), which is second countable. To see openness, join a small disk in the facet about a relative interior point to any interior point of \(T\); this contains the whole sufficiently small neighborhood of the disk center on the positive side of its supporting plane, with strict interior at positive height.

The axial map must send \(v\) to \(u\), and hence its axis is the line of \(u+v\):
\[
 J_{u,v}=2a_{u,v}a_{u,v}^{T}-I,\qquad
 a_{u,v}=\frac{u+v}{|u+v|}.
\]
For each of the countably many \(u\), the directions \(v\in\mathcal O\) for which \(J_{u,v}S_v=S_v\) form a relatively closed set. Indeed \(u+v\ne0\) on \(\mathcal O\), and for \(v_j\to v\) each interior point of \(S_v\) is in \(S_{v_j}\) eventually. Taking the limit shows the inclusion for interior points, hence for all of \(S_v\), and the involution gives equality. Baire's theorem now gives a fixed \(u\) on an open nonempty subset \(\mathcal V\) of \(\mathcal O\). One of \(x,y\), say \(x_0\), has \(u\cdot x_0>0\) because the segment between them meets the interior of \(T\). For every \(v\in\mathcal V\), \(x_0\in\partial S_v\), so \(J_{u,v}x_0\in\partial S_v\), and its \(v\)-height equals \(u\cdot x_0>0\). Thus \(J_{u,v}x_0\in\partial T\). But \(v\mapsto (u+v)/|u+v|\) is a diffeomorphism onto the open hemisphere of \(u\), with inverse \(a\mapsto 2(a\cdot u)a-u\). Since \(a_{u,v}\cdot x_0>0\) for all these \(v\), \(a\mapsto (2aa^T-I)x_0/|x_0|\) is likewise a diffeomorphism from the appropriate hemisphere to the sphere minus \(-x_0/|x_0|\). This would give an open spherical patch in \(\partial T\), impossible. Thus \(T\) is a halfspace.

## 2. Comparing two boundary sheets

Write \(T=\{x:n\cdot x\ge0\}\) with inward unit normal \(n\), and \(W=n^\perp\). The unique supporting plane of \(K\) at zero is \(W\). In a neighborhood of zero, its boundary is the lower graph \(z+f(z)n\) over a neighborhood of zero in \(W\), where \(f\) is convex, \(f\ge0\), and \(f(0)=0\). For details, a positive point of the \(n\)-ray is interior, so all nearby vertical lines have a common positive interior height. Their lowest points give the convex graph, and points strictly between the lower graph and this interior height are interior. A nonzero subgradient of \(f\) at zero would give a different local, hence global, support plane. Thus \(f\) is differentiable at zero with derivative zero.

Let \(g\) be the gauge of \(K\), finite and locally Lipschitz on \(\operatorname{int}T\), and bounded there below by \(c_0|x|\) for some \(c_0>0\). It may be infinite on rays not meeting \(K\) away from zero. Positive homogeneity gives the cone inequality \(v\cdot x\ge t c\,g(x)\) in the interior of \(T\) for the cut at height \(tc\).

Fix a unit \(v\ne\pm n\) and \(c>0\). Denote by \(J_t\) the axial map for the cut at height \(tc\). Its unit axis, oriented by the spherical first moment, tends to \(a_0=(n+v)/|n+v|\); thus \(J_t\to J_0=2a_0a_0^T-I\), where \(J_0 n=v\) and \(J_0v=n\). Indeed the first moments converge to that of the spherical wedge \(T\cap\{v\cdot x\ge0\}\). The link indicators converge off this wedge boundary by the ray argument in §1. The wedge moment is a positive multiple of \(n+v\) by the orthogonal symmetries exchanging \(n,v\) and fixing their span pointwise. At positive \(t\) the first moment is nonzero, as its \(v\)-component is positive, and so specifies the axis uniquely.

For fixed \(y\in v^\perp\) with \(n\cdot y>0\), a boundary point of the cut cone is
\[
 x_t=y+s_t v,\qquad s_t=t c\,g(y+s_t v),\qquad s_t/t\longrightarrow c\,g(y).
\]
Existence and uniqueness near \(y\) follow by the contraction in \(s_t\) from the local Lipschitz bound for \(g\). The left-minus-right side is strictly increasing in \(s_t\), ensuring this is a boundary point. The rotated point \(x'_t=J_t x_t\) tends to \(J_0 y\in W\), with \(v\)-height tending to \(n\cdot y>0\). Therefore its rescaling \(tc\, x'_t/(v\cdot x'_t)\) belongs to the boundary of the cut in \(K\), and to \(\partial K\): an interior point of \(K\) on the cut would be an interior ray of its cone. This point tends to zero, so it is on the lower graph. With \(P_W\) the orthogonal projection onto \(W\), this gives the exact relation
\[
 L_t(y)+s_t A_t
 =\frac{v\cdot x'_t}{tc}\,
 f\!\left(\frac{tc\,P_W x'_t}{v\cdot x'_t}\right),\qquad
 L_t(y)=(J_t n-v)\cdot y,\quad A_t=(J_t n)\cdot v\longrightarrow1 .
\tag{2}
\]
Both \(L_t\) and \(A_t\) come from the same \(J_t\) for the entire cut.

Here is the resulting comparison of blow-up limits. Suppose along some sequence \(t\downarrow0\) there are positive numbers \(h_t\) with \(f(t\,\cdot)/h_t\to F\) locally uniformly on \(W\) and \(t^2/h_t\to\kappa<\infty\). Divide (2) by \(h_t/t\). Test a basis of \(v^\perp\) in the open halfspace \(n\cdot y>0\). The divided right sides and divided \(s_t A_t\) are bounded, so \(tL_t/h_t\) is a bounded sequence of linear forms. On a subsequence it converges to a form \(L_{v,c}\) on \(v^\perp\); this subsequence can depend on \(v,c\) but does not alter \(F,\kappa\). For every \(y\in v^\perp\) with \(n\cdot y>0\), the limit of (2) is
\[
 L_{v,c}(y)+\kappa c\,g(y)
 =\frac{n\cdot y}{c} F\!\left(\frac{c J_0 y}{n\cdot y}\right).
\tag{3}
\]

## 3. Existence and rigidity of the second blow-up

First \(f(z)=O(|z|^2)\) at zero. If not, set \(m(t)=\max_{|z|\le t} f(z)\) for small radii. Choose \(t_j\downarrow0\) with \(m(t_j)/t_j^2\to\infty\) and
\(m(s)/s^2\le m(t_j)/t_j^2\) for \(t_j\le s\le t_0\) for a fixed sufficiently small \(t_0\). To do this, start with radii witnessing unboundedness and take a maximum of the continuous ratio on each interval from that radius to \(t_0\). Then \(f(t_j w)/m(t_j)\le\max(1,|w|^2)\) locally for all large \(j\). Nonnegative convex functions bounded on larger balls are equi-Lipschitz on smaller ones, so a subsequence converges locally uniformly to a nonnegative convex \(F\), zero at zero and with maximum one on the unit ball. Relation (3) applies with \(\kappa=0\). On any affine hyperplane \(\{w\in W:v\cdot w=c\}\) not through zero, substitute \(y=J_0 w\), so \(y\in v^\perp\), \(n\cdot y=c\), and \(F(w)=L_{v,c}(J_0w)\). All such hyperplanes arise by taking \(v\) tangent to \(W\) and choosing its sign. Thus \(F\) is affine on every line not through zero, each lying in such a hyperplane because \(\dim W\ge2\), and then on all other lines by continuity under translation. This makes \(F\) globally affine, contradicting its nonnegativity, vanishing at zero, and positive maximum.

Now \(f(tw)/t^2\) is locally compact with limits bounded by \(C|w|^2\), and (3) applies with \(\kappa=1\). The difference of any two limits is affine on every hyperplane just considered, by subtraction with \(y=J_0w\). Thus the difference is affine globally and the bound at zero implies it is zero. The unique limit \(F\) is positively two-homogeneous because \(f(t r w)/t^2=r^2 f((tr)w)/(tr)^2\) for \(r>0\). For each \(v\ne\pm n\), (3) with \(c=1\) becomes
\[
 (n\cdot y)g(y)=F(J_0y)-(n\cdot y)L_{v,1}(y)
 \qquad(y\in v^\perp,\ n\cdot y>0).
\tag{4}
\]

For a unit \(e\in W\), compare (4) for \(v=e\) and \(v=-e\) at \(y=n+z\), \(z\in W\cap e^\perp\). Their limiting involutions send \(y\) to \(e-z\) and \(-e-z\), respectively. Consequently \(F(e+z)-F(-e+z)\) is affine in \(z\). By positive homogeneity and swapping the two terms for negative \(b\), for some linear form \(P_e\) and scalar \(q_e\) this reads
\[
 F(be+z)-F(-be+z)=b P_e(z)+q_e b|b|
 \qquad(b\in\mathbb R,\ z\in W\cap e^\perp).
\tag{5}
\]
Let \(G\) be the odd part of \(F\). Its reflection difference in (5) is just \(q_e b|b|\). Summing coordinate reflections of any orthonormal basis \(e_1,\dots,e_k\) of \(W\) gives
\[
 G(w)=\tfrac12\sum_{i=1}^k q_{e_i} w_i|w_i|,\qquad w_i=e_i\cdot w.
\]
If \(q_{e_i}\ne0\), this expression is not twice differentiable in the \(e_i\) direction at any nonzero \(w\in e_i^\perp\) with all other coordinates nonzero. But one can choose another orthonormal basis in which every coordinate of this fixed \(w\) is nonzero; in that basis the same formula is quadratic in a neighborhood of \(w\). This contradiction shows every reflection coefficient \(q_e\) is zero. In particular \(G=0\). Now (5) makes \(F-F\circ R\) quadratic for every orthogonal hyperplane reflection \(R\), hence for every orthogonal transformation by composing reflections. Average the differences over the orthogonal group of \(W\). This still gives a quadratic form (its coefficients are recovered from finitely many evaluations and can be integrated), while the average of \(F\) is a multiple of \(|w|^2\). Therefore \(F\) itself is quadratic.

## 4. Recovering the whole body

Equation (4) now says that \(x\mapsto (n\cdot x)g(x)\) is quadratic on \(v^\perp\cap\{n\cdot x>0\}\) for every \(v\ne\pm n\). On the affine plane \(n\cdot x=1\), each line lies in such a linear hyperplane: its affine span with zero has dimension two and is contained in a central hyperplane, which cannot be \(n^\perp\). Thus \(z\mapsto g(n+z)\) on \(W\) is a polynomial of degree at most two on every line. In coordinate directions this implies a multivariate polynomial by iterated degree-two interpolation at three fixed coordinate values. By restricting that polynomial to lines through zero, its total degree is at most two. Homogeneity now makes
\[
 Q(x)=(n\cdot x)g(x)\quad(n\cdot x>0)
\]
the restriction of a homogeneous quadratic form on \(\mathbb R^d\). On \(W\setminus\{0\}\) its value is positive: for \(w\ne0\) in \(W\), the quadratic polynomial \(g(n+s w)\) grows at least as \(c_0|n+s w|\) at both ends of the real line, forcing its leading coefficient \(Q(w)\) to be positive. On all other nonzero points the form is positive by the positive-height gauge and by evenness of a quadratic form. Consequently \(Q\) is positive definite.

On the positive-height halfspace, membership in \(K\) is equivalent to \(g(x)\le1\), hence \(Q(x)\le n\cdot x\). Both bodies are closures of their positive-height parts (for \(K\) take convex combinations with any interior point). The latter set is an ellipsoid with zero on its boundary, so it equals \(K\).

Conversely, any ellipsoidal section gives an invertible linear image of the Lorentz cone from an apex outside the cut. As one nappe of an indefinite quadratic form of signature \((d-1,1)\), it has the axial symmetry along the negative eigendirection. This familiar fact is also recorded in [Seeger–Torki, *Ellipsoidal Cones* (2020), Theorem 2.4 and §3.4](https://journalofconvexanalysis.com/articles/jca27031/jca27031.pdf#page=6).

**Nearby prior.** [Bianchi–Gruber (1987), Conjecture 2, p. 344](https://people.dimai.unifi.it/bianchi/lavori/bianchi_gruber_characterization_ellipsoids.pdf#page=1) uses cones generated by the whole body from variable exterior apexes on an enclosing topological sphere. The [Gruber–Ódor exterior smooth theorem (1999)](https://doi.org/10.1007/s000130050414) concerns those whole-body cones, not cones over varying cuts from one fixed apex. Their projective-center characterization for a \(C^4\) positive-curvature body, [as stated in Soltan's 2019 survey, Theorem 12.4](https://www.researchgate.net/publication/329744219_Characteristic_properties_of_ellipsoids_and_convex_quadrics_Aequationes_Math_93_2019_no_2_371-413), uses all sufficiently near-supporting cuts, not the near-apex hypothesis above. The fixed-body one-section apex-locus theorem is separate, and is not used in the proof of this theorem.
