# Melzak (1965), Problem (28): exact lattice-touching polygon families and the four-side threshold

Call a convex \(m\)-gon **admissible** if some similar polygon has a point of \(\mathbb Z^2\) on each of its closed side segments, as in [Melzak, *Problems connected with convexity*, Problem (28), p. 570](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/D8F67E2AFD2A9E1FF5474D2EA1D6DEDD/S0008439500054874a.pdf/problems_connected_with_convexity.pdf#page=6). Repeated anchors at a shared vertex are allowed. Allowing orientation reversal makes no difference, since one may compose with a reflection preserving \(\mathbb Z^2\).

**Theorem.** Fix any cyclic list of \(m\) outward unit normals which is the normal list of a nondegenerate convex \(m\)-gon. In the space of these polygons modulo translation and positive scaling:
1. The admissible shapes are exactly a countable union of explicit intervals and points, obtained by the two-variable linear inequalities in (2) below. These are affine line intervals in perimeter-one support coordinates, including endpoint contacts.
2. For \(m=3,4\) every polygon is admissible, with contacts in the relative interior of all sides.
3. For \(m\ge5\) the admissible shapes are dense, but meager and null in the shape chamber. They have **exact Hausdorff dimension one**, and every open shape neighborhood contains a nontrivial admissible interval. In particular the universal four-side threshold holds for every fixed choice of normals, not just for arbitrary polygons collectively.

For unrestricted normals, the admissible location-and-scale parameter set has Hausdorff dimension \(m+4\) for \(m\ge4\) in the \(2m\)-dimensional manifold of cyclically labeled \(m\)-gons. An explicit algebraic pentagon which fails is given in §3.

### 1. Exact affine charts of all admissible polygons

Write \(n_1,\ldots,n_m\) for the normals, \(Nh=(\langle n_i,h\rangle)_i\) for \(h\in\mathbb R^2\), and \(P(s)=\bigcap_i\{x:\langle n_i,x\rangle\le s_i\}\). The chamber \(\Omega\subset\mathbb R^m\) of support vectors with all \(m\) sides present at positive length is open and convex. For example, the adjacent line intersections are linear in \(s\), and each must satisfy strictly all unrelated halfplane inequalities; the resulting polygon has each side positive. Equivalently, Minkowski addition adds support vectors and positive side lengths for this fixed normal fan. Translation adds \(N\mathbb R^2\), of dimension two. On the chamber the perimeter is a positive translation-invariant linear function: each side length is the linear, consistently oriented difference of its two adjacent intersections projected to its tangent. Put \(W=\mathbb R^m/N\mathbb R^2\), use an overline for classes in \(W\), and take the perimeter-one affine slice of the projected chamber. Its dimension is \(m-3\).

Let \(J\) denote rotation by \(\pi/2\). For every integer tuple \(\mathbf z=(z_1,\ldots,z_m)\in(\mathbb Z^2)^m\) form known vectors
\[
 U_i=\langle n_i,z_i\rangle,\qquad V_i=\langle n_i,Jz_i\rangle.
\]
An inverse similarity sends \(z_i\) to \(y_i=(aI+bJ)z_i+t\), with \((a,b)\ne(0,0)\), and the exact height condition is
\[
 s=Nt+aU+bV. \tag{1}
\]
It sends the anchor on side \(i\) to a point of the **segment**, not merely the supporting line, if and only if
\[
 \langle n_j,(aI+bJ)(z_i-z_j)\rangle\le0
 \quad\text{for every }i,j. \tag{2}
\]
Indeed the difference subtracts the prescribed extremal height \(s_j\) in (1). This gives an explicit closed homogeneous polyhedral cone \(D_{\mathbf z}\subseteq\mathbb R^2\); strict inequalities for \(i\ne j\) characterize interior side contacts. Conversely (1)--(2) supply exactly such a similar lattice-touching polygon, by inverting the similarity. No step assumes that the anchors are distinct or that the contact is not a vertex.

Thus for each tuple take the image \(\{a\overline U+b\overline V:(a,b)\in D_{\mathbf z}\}\), and intersect it with the perimeter-one shape chamber. The origin \((a,b)=(0,0)\) is excluded automatically by perimeter one. This is an exact classification through linearly constructed intervals or points: the image is convex and lies in a linear space of dimension at most two, while perimeter one cuts any nonempty such space in an affine space of dimension at most one. Its intersection with the open convex chamber remains convex. These intervals are bounded: after translating a chosen vertex to zero, perimeter one bounds every vertex norm and hence all support numbers. An interval may have open endpoints because the chamber excludes collapsed sides. Each tuple domain and its endpoints require only finitely many linear tests with the specified normals, and both directions have been proved; no claim of a finite search bound in the integer labels is made.

### 2. Full low-side range, density and sharp dimensions

Choose any \(s\) in the chamber and points \(x_i\) in the relative interior of its sides. Regard the row functionals \((a,b,t)\mapsto\langle n_i,(aI+bJ)x_i+t\rangle\) as an \(m\)-by-four real matrix. Two columns form \(N\) and the \(a\)-column is \(s\), hence these three columns are independent: \(s=Nt\) would make all supporting lines concurrent, impossible for a bounded full-dimensional polygon. Interior variation of each \(x_i\) along its own side varies the \(i\)th entry of the \(b\)-column \(V_i(x_i)=\langle n_i,Jx_i\rangle\) in a nonempty interval, independently in the different rows. For \(m\ge4\) choose these points so that this column is not in the span of the other three; this is possible since an open box in \(\mathbb R^m\) cannot lie in that three-dimensional subspace. Thus the matrix has rank \(\min(m,4)\).

Round each \(M x_i\) to an integer point \(z_i\), so \(z_i/M\to x_i\). For \(m=3,4\), use \(z_i/M\) in the above matrix. Its rows still have full rank for large \(M\). Solve the perturbed linear height equations exactly for the parameters \((a_M,b_M,t_M)\) close to \((1,0,0)\): choose a nonsingular minor at the limit, keep any remaining variable fixed, and invert the same minor for the rounded data. Then \(y_i=(a_M I+b_MJ)(z_i/M)+t_M\to x_i\), and the equations put each point exactly on its own line. All unrelated side inequalities remain strict by the original positive slack. The linear coefficient on the actual integer tuple is \((a_M I+b_MJ)/M\ne0\). This proves universal admittance without an approximation to the target shape.

For arbitrary \(m\), simply take \(a=1/M,b=0,t=0\) on the integer tuple. This yields heights \(U/M\to s\) and all the contact inequalities stay strict. The admissible shapes are dense after perimeter normalization. For \(m\ge4\), with \(x_i\) chosen by the rank test, the nearby rounded \(\overline U,\overline V\) are linearly independent. The strict cone condition around \((a,b)=(1/M,0)\) then gives a relatively open two-dimensional patch of admissible (unnormalized) shapes in their span, containing \(U/M\). Perimeter normalization yields a nontrivial line interval through the normalized shape. This proves the Hausdorff dimension lower bound one even locally. The countable intervals from §1 prove the upper bound, hence nullity and meagerness for \(m\ge5\) (each closure is contained in a line in the \((m-3)\)-dimensional slice).

For the unrestricted normal list, each tuple parametrization (1) is smooth in the \(m\) cyclically ordered angles and four free real parameters. Its local Lipschitz images, countably exhausted on bounded angle/parameter charts and over tuples, have Hausdorff dimension at most \(m+4\). For the reverse bound at one chosen normal list and support vector, the previous rounding step supplies a fixed tuple with strict constraints at the chosen nearby heights and rank four in (1). Both conditions persist in an open parameter neighborhood of the normals and the similarity parameters; the map to normal angles and heights is locally an embedding of dimension \(m+4\), since a fixed four-row minor recovers the similarity parameters continuously from those coordinates. Strict contact is used at the lower bound only, not in the exact chart.

### 3. Explicit nonexample and priority

Take five rational unit normals
\[
 (1,0),\ (3/5,4/5),\ (-3/5,4/5),\ (-4/5,-3/5),\ (3/5,-4/5)
\]
in cyclic order. Use heights \(s_1=s_2=1,\ s_3=1+\sqrt2/100,\ s_4=1+\sqrt3/100,\ s_5=1+\sqrt5/100\). The normals positively span the plane (each consecutive angle gap is smaller than \(\pi\)), and \(s_i n_i\) satisfies all unrelated inequalities strictly since the other dot products are at most \(3/5\) and heights are between 1 and 1.023. Thus all five sides are present. For these rational normals, choose rational quotient coordinates on \(W\) by eliminating the first two heights with a translation. For any integer anchors, \(\overline U,\overline V\) have rational coordinates, so (1) would require the three coordinates of \(\overline s\) to lie in the \(\mathbb Q\)-linear span of two numbers \(a,b\). In fact they are \(\mathbb Q\)-linearly independent: each is rational plus one of \(\sqrt2/100,\sqrt3/100,\sqrt5/100\), and \(1,\sqrt2,\sqrt3,\sqrt5\) are independent over \(\mathbb Q\) (individual sign automorphisms in the multiquadratic field). This contradiction applies even to lattice contacts of the full supporting lines.

Melzak asks exactly for segment contacts up to similarity, not for lattice vertices, fixed scale, or contacts of infinite side lines. Targeted problem-number, exact wording, and related polygon/tangent searches located no primary theorem matching this fixed-normal characterization or the exact dimension and four-side threshold. This is a structural classification with explicit interval tests, not a decidability claim for arbitrary input real numbers. It is independent of Melzak's neighboring continuous contraction Problem (27).
