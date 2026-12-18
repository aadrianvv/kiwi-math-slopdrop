# Local cyclic rigidity and the dihedral counterexample (Horváth–Lángi Problems 1 and 3)

This is a companion to the [global cyclic and unrestricted volume theorem](horvath-langi-inscribed-dplus3-cyclic.md) for \(d+3\) unit-sphere vertices. Let \(d=2q-2\) be even, \(m=d+3=2q+1\). We prove that every combinatorially cyclic \(d\)-polytope on the unit sphere satisfying Horváth–Lángi's Property Z is already the unique global cyclic maximizer, the full-circle Fourier model. This resolves the remaining local clause in their Problem 1. In contrast their Problem 3 is false: for every even \(d\ge4\) and every \(n\ge d+3\) there are dihedrally symmetric cyclic configurations on the unit sphere not congruent to the equal-radius Fourier model, even a continuous family.

Sources: [Horváth–Lángi, §5 and Definition 1](https://arxiv.org/pdf/1402.6496) for the literal questions; [Lluis Eriksson, AIRR v1 Theorem 1.3(b,c) and §3](https://airr.science/papers/ARR-2026-69NAJGNZV58SM8MH/ARR-2026-69NAJGNZV58SM8MH-v1.pdf) for the weighted odd-star operator and its connection to a weighted cycle. The latter paper concerns orthogonal simplex projections, not the inscribed critical points. We include a direct difference proof of the one-way spectral connection used here. The companion global theorem also records the half-circle typographical issue in the displayed Horváth–Lángi coordinates. The positive local claim is for their intended regular-dihedral, full-circle realization. No exact prior for the local inscribed result or negative dihedral answer turned up in targeted searches.

## 1. Positive multipliers and a weighted Gale formula

Let \(v_i\) be the vertices of a cyclic inscribed realization \(P\), with \(F=|P|\). By the Gale argument of the companion note its two-dimensional Gale diagram has no zero row, no parallel or antiparallel pair, and a cyclic order with exactly \(q\) rays between each ray and its opposite. In particular every \(d+1\) vertices are affinely independent. All simplex determinant signs persist under arbitrary sufficiently small perturbations of the vertices in Euclidean space, so \(F\) is differentiable near this configuration: use the determinant sum from a triangulation of the unchanged configuration type.

Property Z means that with all other vertices fixed, varying one vertex in some neighborhood on the unit sphere cannot increase \(F\). Hence \(\nabla_{v_i}F=F\lambda_i v_i\). The multiplier \(\lambda_i\) is strictly positive: the hull of the other vertices is full dimensional, and the old vertex is outside it. Near \(v_i\) the set of strictly visible facets of that hull stays fixed, because no \(d+1\) vertices are affinely dependent. The volume added to that hull is the sum of pyramidal volumes over the visible facets. In the direction \(v_i-u\), where \(u\) is a point interior to that hull, every one of these volumes has strictly positive derivative (compare its signed distances to the facet plane from the new and interior points). On the other hand \(v_i\cdot(v_i-u)>0\). This proves positivity.

Translation invariance and the first variation of \(F((I+tM)v)=|\det(I+tM)|F(v)\), for arbitrary real \(M\), give
\[
 \sum_i\lambda_i v_i=0,\qquad
 \sum_i\lambda_i v_iv_i^{\mathsf T}=I_d,\qquad
 \sum_i\lambda_i=d.                                          \tag{1}
\]
Put \(w_i=\lambda_i/d>0\), so \(\sum w_i=1\). Take these weights as fixed from now on. For an arbitrary cyclic configuration \(r_i\) with the vertices labelled in counterclockwise Gale order (choose the orientation of the ancillary plane), write
\[
 \bar r=\sum_iw_i r_i,\quad
 C=\sum_iw_i(r_i-\bar r)(r_i-\bar r)^{\mathsf T},\quad
 U_w=[\,\sqrt{w_i}(r_i-\bar r,1)\,]_i .
\]
Let \(x,y\) be oriented orthonormal columns in the nullspace of \(U_w\), with Gale rows \(g_i=(x_i,y_i)\). Compared with an unweighted Gale basis, this amounts to positive row scaling by \(w_i^{-1/2}\), followed by an invertible change of basis. Thus the interleaving by opposites is the same, and \(x,y\) are orthogonal to \(c=(\sqrt{w_i})_i\).

For each generic Gale direction we can triangulate as in the companion note. The maximal minor of the unweighted augmented matrix with omitted pair \(\{i,j\}\) now has absolute value
\(\sqrt{\det C}\sqrt{w_iw_j}|\det(g_i,g_j)|/\sqrt{\prod w_i}\),
by complementary orthogonal minors. Average with weight \(w_j\) on a direction just counterclockwise of \(-g_j\). The open cone from \(g_a\) to \(g_{a+\ell}\), \(1\le\ell\le q\), contains exactly those opposite rays with labels \(a+q+1,\ldots,a+q+\ell\), and the same selected directions. Therefore
\[
 d!|\operatorname{conv}(r_i)|
   =\frac{\sqrt{\det C}}{\sqrt{\prod_iw_i}}x^{\mathsf T}Ky,\qquad
 K_{a,a+\ell}
   =\sqrt{w_a w_{a+\ell}}
     \sum_{t=1}^{\ell} w_{a+q+t},\quad
 K_{a+\ell,a}=-K_{a,a+\ell}.                                \tag{2}
\]
All indices in \(K\) are taken modulo \(m\); this is the Eriksson weighted odd-star matrix. Denote its skew compression to \(c^\perp\) by \(K_0\). For any unit-sphere vertices, \(\operatorname{tr} C=1-\|\bar r\|^2\le1\) and \(\sqrt{\det C}\le d^{-d/2}\). Both inequalities are equalities for the original configuration by (1).

At the original configuration, the weighted centered row vectors of the \(d\times m\) position matrix have Gram \(C=I_d/d\), are orthogonal to \(c\), and span the complement of the Gale plane in \(c^\perp\). Vary that plane arbitrarily and smoothly nearby, with a smooth local orthonormal basis of the complementary row space, scaled by \(d^{-1/2}\). Dividing column \(i\) by \(\sqrt{w_i}\) gives positions \(r_i(t)\) with weighted centroid zero and covariance \(I_d/d\). These variations need not keep individual radii fixed, but \(\sum_iw_i\|r_i(t)\|^2=1\) exactly. The first variation of volume along them is zero by \(\nabla_{v_i}F=dF w_i v_i\). They preserve the Gale cyclic order locally. Consequently \(x^{\mathsf T}K_0y\) is stationary on oriented planes in \(c^\perp\). Varying each basis vector into the orthogonal complement of the plane there gives \(K_0y=\sigma x,\ K_0x=-\sigma y\), where \(\sigma=x^{\mathsf T}K_0y>0\) by (2).

## 2. One cyclic winding makes the stationary singular value the largest

For a nonzero skew eigenvalue \(i s\) of \(K_0\), choose a corresponding complex eigenvector \(v\in c^\perp\). Set \(u_i=v_i/\sqrt{w_i}\), \(z_i=w_i u_i\), so \(\sum z_i=0\). If \(L_{ij}\) denotes the sum of \(w\)'s in the forward circular interval from \(i+q+1\) of length \((j-i\bmod m)\), then
\[
 (Kv)_i/\sqrt{w_i}=\sum_j (L_{ij}-{\bf1}_{\{(j-i\bmod m)>q\}})z_j .
\]
When \(i\) increases by 1, the \(L\)-sum changes by \(z_i\): subtract \(w_{i+q+1}\) from all coefficients, add 1 back at \(j=i\), and use \(\sum z=0\). The indicator sum changes by \(z_i-z_{i+q+1}\). Thus the difference of these expressions is \(z_{i+q+1}\). Compression changes the expression by a constant in \(i\) and leaves its difference unchanged, so \(i s(u_{i+1}-u_i)=z_{i+q+1}\). Define \(f_{i+q+1}=i s\,u_i\). It follows that
\[
 f_{i+1}-f_i=z_i,\qquad
 (L_w f)_i:=\frac{f_i-f_{i-1}}{w_{i-1}}-\frac{f_{i+1}-f_i}{w_i}
  =\frac{w_{i+q}}{s^2} f_i.                                  \tag{3}
\]
For the second identity the difference is \(u_{i-1}-u_i=(f_{i+q}-f_{i+q+1})/(i s)\), and \(i+2q+1\equiv i\). In particular \(f\) is centered for the positive vertex weights \(\nu_i=w_{i+q}\).

Apply this to \(v=x+iy,\ s=\sigma\). The planar polygon with consecutive vertices \(f_i\) is strictly convex: its nonzero edge vectors \(z_i=\sqrt{w_i}(x_i+iy_i)\) have the ordered Gale rays. For a fixed edge, determinants against the remaining edge vectors form a strictly positive block followed by a strictly negative block (no parallel or opposite pairs), with total zero since the polygon closes. All partial sums other than endpoints are positive. Thus all other vertices are strictly to the left of that oriented edge, proving convexity and distinctness. The weighted mean is zero by (3) and lies strictly inside this polygon.

Let \(M=\operatorname{diag}(\nu)\). The real and imaginary coordinate functions of \(f\) are independent eigenfunctions of \(L_w f=\sigma^{-2} M f\); they are independent since the polygon is two-dimensional. A scalar second-order recurrence with nonzero adjacent coefficients determines a periodic eigenfunction from two consecutive entries. Hence \(\sigma^{-2}\) has multiplicity exactly two for \(M^{-1/2}L_wM^{-1/2}\). Project the polygon linearly to a real coordinate that vanishes on the line from zero to one of its vertices, say \(f_j\). The two sides of this line give opposite signs, each occupying a single arc along the polygon, since the line crosses its interior. When coordinate \(j\) is deleted, the real eigenfunction of the resulting principal path matrix has exactly one sign change after zero entries are ignored. A potential second zero at the other crossing point of the line is isolated and has opposite neighbor signs. Multiplying by \(M^{1/2}\) preserves all signs.

Here the relevant elementary Sturm fact is that this path eigenvalue is the second smallest. For completeness, an irreducible real tridiagonal path matrix \(H\) with negative off-diagonal entries has simple eigenvalues by the left endpoint recurrence. If the real eigenfunction \(f'\) has no zeros, substituting \(z_i=f'_i a_i\) gives
\[
 z^{\mathsf T}(H-\xi I)z
 =-\sum_{\{i,i+1\}}H_{i,i+1} f'_if'_{i+1}(a_i-a_{i+1})^2
\]
at its eigenvalue \(\xi\). Exactly one coefficient is negative, so the quadratic form has precisely one negative direction, by switching variables to the independent successive differences and one constant. If there is one interior zero, delete it: the two remaining path blocks have eigenfunctions of one strict sign, hence each has \(\xi\) as its least eigenvalue (Perron–Frobenius applied to a large scalar shift minus each block). Interlacing with these two equal first eigenvalues shows the second eigenvalue of \(H\) is \(\xi\). The path here has no endpoint zeros, both by the polygon intersection and by its endpoint recurrence.

Cauchy interlacing on deleting \(j\) from the full cycle now puts the double eigenvalue \(\sigma^{-2}\) in positions 2 and 3 of the full eigenvalue list, in ascending order: if its first position were \(k\), the simple path would contain it at position \(k\), which is 2. Thus \(\sigma^{-2}\) is the smallest positive cycle eigenvalue; the zero eigenvalue is simple by connectivity. Formula (3) applies to every nonzero skew eigenvalue \(i s\), and associates a positive cycle eigenvalue \(s^{-2}\), so \(|s|\le\sigma\). This proves \(\sigma=\|K_0\|_{\rm op}\).

It follows from (2) and \(\det C\le d^{-d}\) that **every** cyclic inscribed competitor has volume at most \(d^{-d/2}\sigma/(d!\sqrt{\prod w_i})\), with the weights kept fixed and its labels assigned in its own Gale cyclic order. The original Property Z point attains both bounds. It is therefore the global cyclic maximizer and is congruent to the full-circle Fourier realization by the companion theorem.

## 3. Dihedral symmetry alone is not rigidity

For even \(d=2r\ge4\) and \(n\ge d+3\), take arbitrary \(a_1,\ldots,a_r>0\) with \(\sum_h a_h^2=1\), and put
\[
 p_i=(a_h\cos(2\pi hi/n),\,a_h\sin(2\pi hi/n))_{h=1}^{r},
       \qquad i=0,\ldots,n-1.                                 \tag{4}
\]
Every point is on the unit sphere; positive diagonal scaling of the ordinary trigonometric realization preserves the cyclic face type. The shifts \(i\mapsto i+1,\ i\mapsto-i\) act by block rotations and reflections, giving \(D_n\) of order \(2n\). There are no further isometries: their vertex permutations embed faithfully in the combinatorial automorphism group, which is \(D_n\) for even \(d,\ n\ge d+3\) by Kaibel–Waßmer (as stated in [Lotter–Preiß, *Cyclic polytopes through the lens of iterated integrals*, Theorem 3.7](https://lematematiche.dmi.unict.it/index.php/lematematiche/article/download/2745/1234/8285#page=9)). The vertex centroid is zero, and Fourier orthogonality gives the scatter eigenvalues \(n a_h^2/2\), each with multiplicity two. If the \(a_h\) are not all equal, the spectrum differs from the equal-radii model, which precludes congruence. Varying the unordered squared radii produces a continuum.

This refutes Problem 3 even at \(d=4,n=7\), where any two unequal positive radii work, and at \(d=6,n=9\). In those dimensions the same examples have all distances \(\|p_{i+k}-p_i\|\) independent of \(i\), as in the symmetry premise of Horváth–Lángi Theorem 5. The proof's inference from the origin being the unique common fixed point of the group to the unit ball being the Löwner ellipsoid is not valid: different Fourier blocks may have different semiaxes. One can see a strictly better enclosing ellipsoid directly by scaling the unit ball by \(\operatorname{diag}(\sqrt r\,a_h I_2)_h\); it contains all points in (4) and has volume ratio \(r^r\prod_h a_h^2<1\) for unequal radii. These configurations do not satisfy Property Z except at equal radii, as shown above in the \(n=d+3\) case.

The same unequal-radius examples refute the equal-radius similarity conclusion of [Lángi, *A characterization of affinely regular polygons*, Aequationes Math. 92 (2018), 1037–1049, Theorem 3, (3.2)⇒(3.3)](https://arxiv.org/pdf/1706.03036#page=3). Indeed, the cyclic shift is an explicit orthogonal map, but the equal-radius models in (3.3) have isotropic scatter in even dimension; the scatter eigenvalue ratios of (4) are not all one, and similarity does not change those ratios. The rotation-block decomposition of the symmetry does not force the starting vector to have equal lengths in the blocks.
