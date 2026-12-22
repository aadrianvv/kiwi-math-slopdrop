# Flat fillings minimize Minkowski tube volume for a zonoid plus a three-dimensional convex factor

**Theorem.** Let \(D\) be a compact convex \(k\)-dimensional disk in an affine \(k\)-plane \(E\subset\mathbf R^m\) with \(1\le k<m\). Let \(S\) be a compact set containing \(\partial_E D\), whose fundamental \((k-1)\)-cycle over \(\mathbf F_2\) bounds in every open neighborhood of \(S\). For \(k=1\) the cycle is the sum of the two endpoints. In particular, \(S\) may be the image of any compact manifold filling the boundary once, without an immersion or orientability requirement. If \(C\) is any nonempty compact convex set of affine dimension at most three and \(Z\) is any zonoid, then
\[
 |S+C+Z|_m\ \ge\ |D+C+Z|_m .                                      \tag{1}
\]
With \(Z=\{0\}\), the same conclusion holds for every \(C\) of affine dimension at most \(m-k+1\). If \(Z\) has a positive-radius Euclidean ball as a Minkowski summand **with zonoid remainder**, equality holds only for \(S=D\). The sum \(C+Z\) need not be symmetric, and the theorem applies to all ambient dimensions and all codimensions.

**Priority and scope.** This addresses a concrete class in [Burago–Ivanov, Annals of Mathematics 156 (2002), §3.4](https://www.pdmi.ras.ru/~svivanov/papers/finvol.pdf#page=10), [publisher record](https://annals.math.princeton.edu/2002/156-3/p05). Their question compares the ordinary Euclidean volume of \(S+B\) to \(D+B\) for a prescribed round disk boundary and arbitrary convex thickener \(B\). They explicitly record the affirmative results for curves and for ambient codimension one. We use their curve result for the one-dimensional slices and include an independent elementary codimension-one argument for the topological scope used here. The higher-codimension zonoid-plus-three-dimensional-factor and the direct codimension-dependent statements are the new scopes; it is not the unrestricted convex-thickener problem, nor the separate Holmes–Thompson chain-minimality conjecture in the same paper. Targeted searches for §3.4 and zonoid/low-dimensional Minkowski factors did not locate this result.

## 1. Three elementary reductions

We use two compactness facts. If compact \(A_j\to A\) in Hausdorff distance, then \(\limsup_j |A_j|\le |A|\), by comparison with decreasing outer neighborhoods of \(A\). For compact convex sets the volumes converge; e.g., in the full-dimensional case homothetic inner and outer approximations about an interior point squeeze the volume, and otherwise the same upper bound suffices. Minkowski addition is continuous in Hausdorff distance.

For \(v\ne0\) and compact \(A\), Fubini along \(v\)-lines gives
\[
 |A+[0,v]|_d\ \ge\ |A|_d+|v|\;|\pi_{v^\perp}A|_{d-1},                   \tag{2}
\]
with equality if \(A\) is convex. Indeed, each nonempty fiber of \(A\) grows in length by at least \(|v|\), since the top endpoint contributes an additional interval of that length; for an interval the increase is exact. Iterating (2) for \(Z_0=\sum_{\ell=1}^N[0,v_\ell]\) gives
\[
 |A+Z_0|_d\ \ge\
 \sum_{\substack{I\subseteq[N]\\(v_i)_{i\in I}\ {\rm independent}}}
 |v_{i_1}\wedge\cdots\wedge v_{i_j}|\,
 |\pi_{\operatorname{span}(v_i:i\in I)^\perp}A|_{d-j},
 \qquad j=|I|,                                                        \tag{3}
\]
again with equality for convex \(A\). At each step project the remaining segment vectors into the already chosen orthogonal complement; the product of successive projected lengths is the displayed Gram determinant square root. A zero-dimensional volume is \(1\) for a nonempty projection.

It therefore suffices to prove, for each fixed orthogonal projection \(\pi\) onto \(W\) in this finite sum,
\[
 |\pi S+\pi C|_{\dim W}\ge|\pi D+\pi C|_{\dim W}.                         \tag{4}
\]
Once proved for a zonotope, pass to any zonoid by the two compactness facts. Translations of either summand are immaterial.

## 2. Polyhedral fillings suffice

We first prove the needed comparisons for a \(k\)-dimensional convex polytope \(D\) and \(S\) containing its boundary and the support of a finite mod-two polyhedral \(k\)-chain \(T\) with \(\partial T=\partial D\). This entails no restriction in (1). Indeed, choose inscribed convex \(k\)-polytopes \(D_j\to D\), with radial homeomorphisms \(h_j:\partial D_j\to\partial D\) from a common interior center. Both the polytope and its radial boundary map are uniformly close to their respective limit and the identity. Give \(\partial D_j\) a finite triangulation. By the hypothesis on \(S\), the fundamental singular cycle obtained by applying \(h_j\) to this triangulation is the boundary of a finite singular \(k\)-chain supported in an open \(o(1)\)-neighborhood of \(S\).

Take enough common barycentric subdivisions that every simplex image in the filling has diameter \(o(1)\), and straighten each by affine interpolation of its vertex images. Straightening commutes with the subdivided boundary, because common parameterized faces have the same vertex images; discard degenerate simplices when passing to polyhedral chains. The new boundary is the affine interpolation of \(h_j\) on the subdivided boundary triangulation. Add the triangulated prism between it and the identity triangulation of \(\partial D_j\). Its vertices move by \(o(1)\); every prism simplex is within that distance of a single boundary simplex of \(D_j\), hence within \(o(1)\) of \(\partial D\subset S\). The resulting polyhedral chain has boundary exactly \(\partial D_j\) and support in an \(o(1)\)-neighborhood of \(S\). Apply the polyhedral version to the compact support together with \(\partial D_j\), and use the upper volume bound for its entire \(o(1)\)-neighborhood inside \(S+o(1)\mathbb B\) and convex continuity on the right. This also covers arbitrary topological fillings under the stated homology condition.

For the polyhedral version, under any linear projection the image of \(S\) contains \(\pi\partial D\). If \(\operatorname{rank}(\pi|_E)<k\), every fiber through \(D\) has a point of \(\partial D\), so \(\pi\partial D=\pi D\), giving (4) immediately. If \(\dim W=k\) and the restriction has rank \(k\), the projected chain fills the projected boundary in \(W\). The only compact top-dimensional polyhedral chain in \(W\) with that boundary is \(\pi D\) itself: a compact top-dimensional cycle has locally constant multiplicity and vanishes on the unbounded region. Thus again \(\pi S\supset\pi D\). Otherwise \(\dim W>k\) and \(\pi|_E\) is injective on the direction space of \(E\); \(\pi S\) contains the support of the projected chain filling \(\partial(\pi D)\). From now on identify this projected space with \(\mathbf R^d\), its flat disk with \(D\), its filling support with \(S\), and its projected factor with \(C\).

## 3. Codimension-one comparison for any convex factor

Write the flat plane as \(E=\{x_d=0\}\) and \(H=\{x_d\le0\}\). The compact polyhedral cycle \(T+D\) bounds a compact \((k+1)\)-chain, for example its cone from a point. Take the symmetric difference of its parity-one region with \(H\), yielding a measurable set \(A\) equal to \(H\) off a compact set. Its indicator has a locally constant representative off
\[
 S^{\rm ext}=S\cup(E\setminus\operatorname{relint}D):
\]
the boundaries of the two mod-two regions cancel on the interior of \(D\) except where the filling is present. This can be seen by checking parity jumps across faces of a common polyhedral subdivision; in a ball disjoint from the support of the boundary, neighboring cells all have the same parity.

Let \(b_+,b_-\) be points of \(C\) maximizing and minimizing the last coordinate. Put \(M=(E\setminus\operatorname{relint}D)+C\) and \(\Omega=\mathbf R^d\setminus M\). For \(y\in\Omega\),
\[
 1_{S+C}(y)\ \ge\ 1_A(y-b_+)-1_A(y-b_-).
\tag{5}
\]
If \(y-C\) misses \(S\), it misses the whole \(S^{\rm ext}\) and is connected, so the two indicators agree; if it meets \(S\), their difference is at most one. Null sets at polyhedral seams do not affect (5). The same difference with \(H\) in place of \(A\) is \(1_{E+C}\) almost everywhere, and on \(\Omega\), \(E+C\) agrees with \(D+C\).

Write \(G=1_A-1_H\), a compactly supported integrable correction. All its positive part is above \(E\) a.e.; after translation by \(b_+\) these points lie above all of \(E+C\), thus in \(\Omega\). All its negative part translated by \(b_-\) is similarly in \(\Omega\). It follows that
\(\int_\Omega G(y-b_+)\,dy\ge\int G\ge\int_\Omega G(y-b_-)\,dy\).
Integrating (5) now yields \(|(S+C)\cap\Omega|\ge |(D+C)\cap\Omega|\). On \(M\), \((D+C)\cap M=\partial D+C\): the convex set \((y-C)\cap E\) connecting an interior point of \(D\) to a point outside its relative interior must hit \(\partial D\). As \(\partial D\subset S\), comparison also holds on \(M\). This proves (4) in codimension one.

## 4. In greater codimension the remaining fibers are points or arcs

Return to the finitely many projections in (3). We may first put \(C\) in generic relative position by arbitrarily small rotations of the original factor in \(\mathbf R^m\), leaving the zonotope directions and \(S,D\) fixed; then use compactness. For each fixed \(W\) with injective restriction to \(E\), the projected affine direction space \(V\) of \(C\) generically has its largest possible dimension \(r=\min(\dim C,\dim W)\) and intersects the flat \(k\)-plane direction in dimension \(\max(0,k+r-\dim W)\). The excluded choices are proper rank-minor zero sets in the rotation group: a rotation can put the original direction space onto any space of its dimension, and the indicated maximal ranks hold in ordinary general position. The finite intersection of these open dense conditions supplies rotations tending to the identity.

For the direct comparison take just the identity projection and allow \(r\le c+1\). In the propagation through (3), \(r\le3\) and \(c=d-k\ge2\) automatically give \(r\le c+1\) in each relevant projection. Write \(P=\pi_{V^\perp}\), after translating \(C\) into \(V\). If \(r<c\), the right side is zero by dimension. If \(r=c\), \(P\) has rank \(k\) on the flat plane, so \(PS\supset PD\) by the full-dimensional projection argument in §2. For every \(w\in PD\), the fiber of \(D\) has one point, and the fiber of \(S+C\) contains a translate of \(C\); the flat fiber \(D+C\) has exactly that \(r\)-volume. Integrate over \(w\).

If \(r>c\), then \(r=c+1\) (for the propagated theorem this is \(r=3,c=2\)). The map \(P\) has rank \(k-1\) on the flat plane. For almost every \(w\) in the interior of \(PD\), slice the finite filling chain by \(w+V\). This gives a compact polyhedral one-chain with boundary the two distinct endpoints of the interval \(D\cap(w+V)\). To check the identity, discard projections of all simplices or faces whose projected ranks are smaller than \(k-1\), and all faces of dimension at most \(k-2\). At the remaining \(w\), each meeting \(k\)-simplex contributes an interval, and its endpoints are contributed by its incident \((k-1)\)-faces with exactly their original boundary parity; hence all internal endpoint contributions cancel modulo two. For \(k=1\), the base is a point and this statement is simply the boundary of the original chain. In a finite graph whose only odd-degree vertices are those endpoints, they belong to the same component, so the fiber of \(S\) contains a polygonal path between them. The curve case of [Burago–Ivanov §3.4](https://www.pdmi.ras.ru/~svivanov/papers/finvol.pdf#page=10) in \(w+V\), with arbitrary convex thickener \(C\), says that this path plus \(C\) has volume at least that of the straight interval plus \(C\). Integrate in \(w\) to prove (4). This is the only use of that previously known curve theorem. Inserting (4) in (3), with the compactness reductions, proves (1).

## 5. Strictness with a Euclidean-ball summand

Write \(B=C+Z=B_0+\varepsilon\mathbb B\), with \(B_0=C+Z_1+\varepsilon\mathbb B\) and \(Z_1\) a zonoid. For the compact \(S+B_0\) and convex \(D+B_0\), every projected volume gap in (3) is nonnegative, by (1) in the projected ambient space when the flat projection is injective and has positive codimension. In lower projected rank the projected boundary already equals the projected disk, and in equal dimension use that the filling covers the projection as in §2 (or the same mod-two argument in the stated neighborhood condition by compact approximation). Affine images of convex disks and of their fillings keep the required boundary class when the flat projection is injective.

If \(s\in S\setminus D\), a nonempty open patch of unit directions \(u\) satisfies \(u\cdot s>h_D(u)\) with a uniform positive margin on a smaller patch. Along these lines, the projection of \(S+B_0\) contains the projection interval of \(D+B_0\), and also the projection of \(s+B_0\), an interval of length at least \(2\varepsilon\) extending beyond its upper endpoint by a uniform positive margin. Thus the one-dimensional gap is uniformly positive on that patch. To transfer this through (3), approximate \(\varepsilon\mathbb B\) by zonotopes via finite positive quadratures for its rotationally invariant segment representation. Choose \(m-1\) pairwise disjoint small spherical packets around an orthonormal basis of the perpendicular complement of one separating direction. Their total quadrature weights can be kept bounded away from zero in each packet. A tuple choosing one vector per packet has perpendicular line in the separating patch, and unit-direction wedge norm bounded away from zero. The sum of the corresponding \((m-1)\)-fold coefficients in (3) is therefore bounded below independently of the quadrature. This supplies a uniform strictly positive gap for the zonotope approximants and hence for \(B\) by upper compactness and convex continuity. Finally, if \(S\subset D\), the \(k\)-dimensional projection argument in §2, carried through compact approximation, forces \(S=D\). This proves the claimed rigidity.
