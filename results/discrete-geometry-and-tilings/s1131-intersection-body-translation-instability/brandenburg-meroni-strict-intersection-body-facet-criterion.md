# Strict convexity of the intersection body of a centered symmetric polytope

## 1. Statement and source scope

For a full-dimensional convex polytope \(P=-P\subset\mathbb R^d\), \(d\ge3\), the intersection body \(IP\) has radial function \(\rho_{IP}(u)=\operatorname{vol}_{d-1}(P\cap u^\perp)\) for \(u\in S^{d-1}\). It is convex by Busemann's theorem. Write \(F_j\) for the facets of \(P\), and \(n_j\) for their outward normals.

**Theorem.** \(IP\) fails to be strictly convex if and only if there are a linear hyperplane \(H\), a vector \(v\notin H\), and a linear \((d-2)\)-plane \(L\subset H\) such that
\[
 n_j\cdot v\ne0\quad\Longrightarrow\quad F_j\cap H\subset L
 \qquad\text{for every facet }F_j. \tag{1}
\]
Equivalently, for some \(H,v\) as above the union of the central cuts of the nontangent facets has linear span of dimension at most \(d-2\). In particular, if for every \(H\) the outward normals of the facets whose intersections with \(H\) have dimension \(d-2\) span \(\mathbb R^d\), then \(IP\) is strictly convex. Indeed, such an intersection cannot be contained in \(L\): its affine hull has dimension \(d-2\) but lies on the supporting plane \(n_j\cdot x=h_P(n_j)>0\).

This answers the **centered origin-symmetric part** of Brandenburg–Meroni's [Open Question 4, J. Algebraic Combin. 60 (2024), 127–143, end of §5](https://link.springer.com/article/10.1007/s10801-024-01328-9): characterize when the intersection body of a polytope is strictly convex. It includes arbitrary dimensions and all degenerate facet/section incidences in that class. No arbitrary placement, translated or nonsymmetric conclusion is asserted. In \(d=2\), \(IP\) for centered symmetric \(P\) is twice a rotation of \(P\), so not strictly convex. Example 5.6 of the paper previously gave numerical evidence for strict convexity of the centered regular icosahedron (see the [authors' numerical continuation archive](https://mathrepo.mis.mpg.de/intersection-bodies/strictly_convex_IP.html)); §5 below supplies an exact check. We also obtain a dense family of strict examples in all dimensions \(d\ge3\).

**Classical equality credit.** Section 2 below is the mid-ray case of the equal-section discussion and Statement III in [Busemann, PNAS 35 (1949), 27–31, especially p. 31](https://www.pnas.org/doi/pdf/10.1073/pnas.35.1.27#page=5), given here with a short log-concave normalization. This also credits his IIa for preservation of strict convexity of a strictly convex input. The additional polytope step is the finite active-normal rigidity in §3, which eliminates dependence of the translation slope on the height, and the exact facet criterion obtained with §4. [Alfonseca–Kim (2015), Theorem 5.4](https://doi.org/10.4153/CJM-2013-039-4) gives local equatorial strictness for symmetric star bodies of revolution in dimensions at least five, not an arbitrary polytopal criterion. A targeted search located no earlier matching facet criterion.

## 2. Equality for two section directions: translates of individual fibers

Suppose \(\partial IP\) contains a nonconstant segment. Its endpoints are linearly independent: a ray has a unique boundary point and opposite rays are joined through the interior. In their two-plane \(D\), choose a quarter-turn \(J\), and put \(L=D^\perp\), \(m=d-2\). Write
\[
 P_x=\{z\in L:x+z\in P\},\qquad f(x)=|P_x|_m,\qquad x\in D.
\]
The function \(f\) is even, log-concave, and continuous and positive in the interior of the projection of \(P\) onto \(D\). Indeed \(f^{1/m}\) is concave there by Brunn–Minkowski; interior points of the projection have interior lifts. Fubini gives \(\rho_{IP}(Ja/|a|)=2|a|\int_0^\infty f(ta)\,dt\), so the gauge of \(Ja\) in \(IP\) is \(\big(2\int_0^\infty f(ta)\,dt\big)^{-1}\). Choose \(a,b\) so \(2Ja,2Jb\) are the endpoints of our segment, and write \(c=(a+b)/2\). The integrals on the three half-rays \(a,b,c\) all equal 1.

Take increasing inverse cumulative functions \(r(s),q(s)\) for the probability densities \(r\mapsto f(ra)\), \(q\mapsto f(qb)\) on their positive half-rays, \(0<s<1\). These are \(C^1\) there, \(r'=1/f(ra)\), \(q'=1/f(qb)\). With \(\lambda=q/(r+q)\) and \(t=2rq/(r+q)\), we have \(tc=\lambda ra+(1-\lambda)qb\), \(t'=2(\lambda^2r'+(1-\lambda)^2q')>0\). Log-concavity and weighted AM–GM give
\[
 f(tc)t'\ \ge\ 2\lambda^\lambda(1-\lambda)^{1-\lambda}\ \ge\ 1,
\]
where the last inequality has equality only for \(\lambda=1/2\). Integration in \(s\) gives equality, since the full half-ray integral in direction \(c\) is 1. By continuity, \(r=q\) pointwise, and the two support intervals have the same endpoint \(T>0\). The derivative identities and pointwise equality now give \(f(ta)=f(tb)=f(tc)>0\) for \(0<t<T\). The support along \(c\) also ends at \(T\), since the integral on \((0,T)\) already equals 1 and the projection has interior along any longer open ray interval if it extends past \(T\).

For each \(0<t<T\), the inclusion of the midpoint Minkowski sum of \(P_{ta},P_{tb}\) in \(P_{tc}\) is an equality in Brunn–Minkowski at equal positive volumes. Thus the two endpoint fibers are translates. For \(m=1\) this is simply equality of interval lengths. The concave function \(f^{1/m}\) on the segment between \(ta,tb\) is constant, because it is equal at both endpoints and their midpoint. By convexity the corresponding affine translates of the endpoint fiber are contained in every intermediate fiber, and equality of volumes gives equality of sets.

## 3. For a polytope the translation slope is constant

Set \(w=b-a\), \(H=L+\mathbb Rc\). For each \(0<t<T\) the preceding conclusion takes the form
\[
 P_{tc+sw}=P_{tc}+sQ(t),\qquad -t/2\le s\le t/2,\quad Q(t)\in L. \tag{2}
\]
The slope \(Q(t)\) is continuous on \((0,T)\). To see this, \(P_x\) varies continuously in Hausdorff distance at interior points of the projection: the outer limit follows from compactness, and for a nearby \(x'\) write \(x'=(1-\eta)x+\eta y\), where \(y\) is in a fixed neighborhood in the projection and \(\eta=O(|x'-x|)\). Combining every point in \(P_x\) with one bounded lift over \(y\) gives the inner limit uniformly. The translation \(tQ(t)\) is recovered by differences of the endpoint support functions along a basis of \(L\), which proves its continuity.

Write the facet inequalities of \(P\) as \(n_j\cdot p\le b_j\), \(b_j>0\). In the full-dimensional fiber \(P_{tc}\) choose \(m\) independent active rows \(n_j|_L\), for instance from the inequalities active at one fiber vertex. For each of these rows the slack, evaluated on \(P_{tc}+sQ(t)\) over \(tc+sw\) at a translated active point, is affine and nonnegative for both signs of \(s\) in (2), and zero at \(s=0\). Therefore
\[
 n_j\cdot Q(t)=-n_j\cdot w
\]
for each of the \(m\) independent rows. There are only finitely many row sets, each defining at most one \(Q(t)\). By continuity \(Q(t)=Q\) on \((0,T)\).

Put \(v=w+Q\), which is transverse to \(H\). Every \(p\in P\cap H\) with \(D\)-projection \(tc\) for \(0<|t|<T\) satisfies \(p+sv\in P\) for \(|s|\le |t|/2\), by (2) and central symmetry. At \(t=\pm T\), apply this to \(\tau p\) with \(\tau\uparrow1\), keeping any \(|s|<T/2\) fixed. If \(p\) also belongs to \(F_j\), availability of both signs forces \(n_j\cdot v=0\). All facet points in \(H\) with \(n_j\cdot v\ne0\) must be in \(L\). This proves necessity.

## 4. The facet pattern yields a whole flat wedge

Conversely assume (1). Fix any \(c\in H\setminus L\) perpendicular to \(L\), and let \(\ell:H\to\mathbb R\) satisfy \(\ell(c)=1\), \(\ker\ell=L\). The facets of the full-dimensional relative polytope \(P\cap H\) are restrictions of facet inequalities of \(P\); any such restriction defining a facet comes from \(n_j\cdot v=0\), by (1) and the supporting-plane observation in §1. Thus the tangent inequalities \(n_j\cdot v=0\) alone characterize \(P\cap H\) inside \(H\). In particular \(p+sv\in P\) implies \(p\in P\cap H\) whenever \(p\in H\).

At each vertex \(p\) of \(P\cap H\) with \(\ell(p)\ne0\), all nontangent inequalities have strict slack. At \(\ell(p)=0\) no slack is needed. The finite vertex set allows a common \(\epsilon>0\) so that
\[
 n_j\cdot p+\epsilon|\ell(p)|\,|n_j\cdot v|\le b_j
\]
for every vertex and every \(j\). Convexity of the left side in \(p\) extends this to all \(P\cap H\). It follows that for \(p\in H\), \(|s|\le\epsilon|\ell(p)|\), membership of \(p+sv\) in \(P\) is equivalent to membership of \(p\) in \(P\cap H\).

Decompose \(v=w+Q\) with \(w\in L^\perp\), \(Q\in L\). Since \(v\notin H\), \(c,w\) are independent. For every real \(t\) the fibers over \(t(c\pm\epsilon w)\) are exactly the translates by \(\pm\epsilon t Q\) of the fiber over \(tc\); this includes when the fiber is empty. Their half-ray integrals are therefore all equal. The gauge formula of §2 gives three vectors \(J(c-\epsilon w),Jc,J(c+\epsilon w)\) with the same positive gauge, the middle vector their midpoint, and scaling to gauge 1 gives a nontrivial boundary segment by convexity. This proves sufficiency.

## 5. Examples and finite verification

**Both possibilities occur in every dimension \(d\ge3\).** A centered prism \(P=P_0\times[-1,1]\) satisfies (1) by taking \(H=\mathbb R^{d-1}\times\{0\}\), \(v=e_d\); the only nontangent facets are the two bases, disjoint from \(H\).

For strict examples, take a centrally symmetric polytope for which every choice of normals from \(d\) distinct antipodal facet pairs is independent, and which has no parallelepiped central hyperplane section. A centrally symmetric \((d-1)\)-polytope with only \(d-1\) facet pairs is a parallelepiped, since its \(d-1\) strip normals must be independent. Thus any section of our polytope has at least \(d\) different facet pairs. Each comes from a different antipodal pair of facets of \(P\), making the sufficient spanning criterion apply.

Such polytopes are Hausdorff dense among origin-symmetric full-dimensional convex bodies. First approximate by a strictly convex origin-symmetric \(K\); for example polarize \(K^\circ+\delta B\) for \(\delta\downarrow0\), whose unique normal at each boundary point follows from the uniqueness of nearest point of \(K^\circ\). No sufficiently close centered symmetric body can have a parallelepiped central hyperplane section. Otherwise choose such bodies tending to \(K\), take a convergent subsequence of their section hyperplanes and line them up by rotations tending to the identity. The sections converge by the uniform centered relative inclusions from Hausdorff convergence and a common inner ball. Their represented forms \(A_i[-1,1]^{d-1}\) admit a convergent subsequence of the bounded matrices \(A_i\); a common inner ball makes the limit matrix invertible. This gives a parallelepiped central section of the strictly convex \(K\), impossible in dimension \(d-1\ge2\). Now approximate \(K\) by intersections of finitely many symmetric supporting strips, and perturb their normals slightly to have every \(d\) distinct pairs independent; this is open dense in any finite list of spanning normal tuples. Approximation persists by the common inner ball and uniform boundedness, and removing redundant strips preserves independence. No claim is made of generic strictness with a fixed arbitrary number of facets or within every combinatorial type.

**Centered regular icosahedron, exact check.** Let \(\phi=(1+\sqrt5)/2\) and take the standard vertices
\[
 (0,\pm1,\pm\phi),\quad(\pm1,\pm\phi,0),\quad(\pm\phi,0,\pm1).
\]
A facet with vertices of both signs for a normal \(u\) of \(H\), or with two vertices on \(H\), intersects \(H\) in a segment and hence forces \(n_j\cdot v=0\) in (1). The six vertex axes give an arrangement of six great circles for \(u\). The icosahedral rotations are transitive on the axes, and the order-five stabilizer rotation about one axis cycles the other five (none can be invariant under a rotation by \(2\pi/5\)). Consequently the pairwise crossings of circles are all equivalent up to antipodes; none is triple because \(u_0=(1,0,0)\) cuts exactly two axes. On each circle the five pairs of antipodal crossings are evenly spaced: the order-five action has step two in the ten crossings, and \(u\mapsto-u\) has step five. Thus the open arcs are all equivalent, with representative \(u_1=(10,\phi,-1)\), orthogonal to \((0,1,\phi)\) only among the axes. Each two-dimensional chamber shares such an arc. Its signs are covered by one of \(u_\pm=(10,\phi\pm1,-1\pm\phi)\), which change only the sign of that vanishing pair relative to \(u_1\). Reversal of \(u\) does not change \(H\).

Use the vertex names \(A=(0,-1,-\phi)\), \(B=(0,1,-\phi)\), \(C=(-\phi,0,-1)\), \(D=(\phi,0,-1)\), \(E=(-1,-\phi,0)\), \(F=(1,-\phi,0)\), \(G=(0,-1,\phi)\), \(U=(\phi,0,1)\). The face labels below are triples of mutually adjacent vertices, with outward normal proportional to the sum of the three vertices. The signs are in the displayed order of the triples; the determinant is of the three normal sums in that row.
\[
\begin{array}{c|c|c}
u&\text{three forced faces and signs}&\det\\ \hline
u_0 & ABC:(0,0,-),\quad ABD:(0,0,+),\quad AEF:(0,-,+)&16+26\phi\\
u_1 & ABC:(0,+,-),\quad AEF:(0,-,+),\quad GUF:(-,+,+)&-6-10\phi\\
u_+ & ABC:(-,+,-),\quad ABD:(-,+,+),\quad ADF:(-,+,+)&10+16\phi\\
u_- & ABC:(+,+,-),\quad ACE:(+,-,-),\quad AEF:(+,-,+)&-10-16\phi
\end{array}
\]
The arithmetic uses just \(\phi^2=\phi+1\). Three independent normals must annihilate \(v\) in every case, impossible. This gives an exact proof of strict convexity at the center, not a claim about translating the icosahedron.
