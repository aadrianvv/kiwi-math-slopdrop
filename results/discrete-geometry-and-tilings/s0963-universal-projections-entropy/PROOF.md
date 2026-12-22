# Universal projections: an exact finite-entropy criterion

*Research draft. Independently checked; no external peer review.*

Let \(\mathcal F\) be a compact Hausdorff-metric family of convex bodies in \(\mathbb R^k\), with \(rB^k\subset F\subset RB^k\) for every \(F\in\mathcal F\), for some \(0<r\le R<\infty\). The following are equivalent:

1. One compact convex body in a finite-dimensional Euclidean space has, for every \(F\in\mathcal F\), an orthogonal \(k\)-projection **isometric to \(F\)**.
2. One convex set in a finite-dimensional Euclidean space, possibly unbounded and not closed, has each \(F\in\mathcal F\) as an affine image.
3. \(\mathcal F\) has finite upper box dimension in Hausdorff distance.

The construction in item 1 preserves origin symmetry when every member of \(\mathcal F\) is origin-symmetric. In that case the same criterion characterizes when a compact uniformly normalized family of \(k\)-dimensional norms can all be embedded linearly isometrically in a single finite-dimensional normed space.

**Original scope.** The last question in [Croft–Falconer–Guy, *Unsolved Problems in Geometry* (1991), A36, printed p. 45](https://dokumen.pub/unsolved-problems-in-geometry-unsolved-problems-in-intuitive-mathematics-1nbsped-9781461269625-9781461209638.html) asks whether a convex set in some finite dimension can have universal similar (or congruent) plane projections. The answer is no, even for affine equivalence or unbounded sources. A36 also asks whether an unbounded three-dimensional source can have universal plane sections; the last section below records the negative implication of [Klee's compact-source dimension method, §§2–4](https://doi.org/10.1007/BF02546358). The compact proper-section obstruction and its extension to compact facets are Klee's prior machinery; [Grząślewicz](https://dml.cz/bitstream/handle/10338.dmlcz/701184/WSAA_08-1980-1_24.pdf#page=4) is the distinct positive construction using exposed codimension-two sections. [Grünbaum and Bessaga](https://amarketplaceofideas.com/wp-content/uploads/2024/06/the-scottish-cafe-book-mathematics-with-selected-problems-from-the-new-scottish-book-2ed.pdf#page=128) already ruled out finite-dimensional isometric universality for **all** two-dimensional norms. The positive finite-entropy converse here uses the general metric parametrization theorem of [Balka–Keleti, *Lipschitz images and dimensions*, Adv. Math. 446 (2024), 109669](https://doi.org/10.1016/j.aim.2024.109669).

## 1. Necessity, including unbounded sources

For any convex source \(K\subset\mathbb R^d\), the directions \(u\) for which \(x\mapsto u\cdot x\) is bounded on \(K\) form a vector subspace \(V\). Its joint projection \(P_VK\) is bounded, because each member of a finite basis of \(V\) gives a bounded coordinate. If an affine image \(Tx+b\) of \(K\) is a compact target, all rows of \(T\) belong to \(V\). Thus the same target is an affine image of the compact convex set \(C=\overline{P_VK}\): the translation is unchanged and the image was already closed. Work in the affine span of \(C\), translating the origin to a relative interior point, so \(C\) contains a relative ball \(B_\rho\) there. If \(TC+b=F\subset RB^k\), then \(b\in F\) and \(\|T\|\le R/\rho\) by evaluating the images of both opposite points of this ball. This works even for a lower-dimensional source in the initial ambient space.

On the now bounded parameter set of \((T,b)\), the map \((T,b)\mapsto TC+b\) is Lipschitz in Hausdorff distance. In particular its image has upper box dimension at most \(k(\dim C+1)\); the same is true of every subfamily. This proves \(2\Rightarrow3\). Of course \(1\Rightarrow2\).

The class of smooth strictly convex bodies in a round sandwich already contains Hausdorff-metric cubes of every finite dimension. In the plane, start with a constant support function and add finitely many disjointly supported smooth bumps with freely varying small coefficients, retaining \(h+h''>0\). Their sup distance is the maximum coefficient distance times a fixed factor if the individual bumps have common sup norm. One may use disjoint antipodal pairs of bumps to keep origin symmetry, and all bodies can be chosen inside the unit disk with a common inner disk. Thus no finite-dimensional source can have all plane convex shapes as affine images, which answers the literal projection question.

## 2. Sufficiency by tensor contraction

Apply Balka–Keleti's Theorem 1.5 to the compact target space \((\mathcal F,\sqrt{d_H})\), whose upper box dimension is twice that of \((\mathcal F,d_H)\). With a Euclidean cube of sufficiently large dimension as their source space, it gives a compact \(Z\subset\mathbb R^q\) and an onto map \(z\mapsto F_z\) with \(\sqrt{d_H(F_z,F_{z'})}\le L|z-z'|\). We can choose any integer \(q>2\overline{\dim}_{\rm B}\mathcal F\). Scale the parameter set by a constant so that
\[
 |z-z'|^2\ \ge\ 2d_H(F_z,F_{z'})/r .                                  \tag{1}
\]
Partition by a finite closed-cube cover of the scaled compact \(Z\); more precisely take their compact intersections \(Z_i\) with \(Z\), choosing each cube small enough that its center \(c_i\) has \(|z-c_i|\le1/2\) for \(z\in Z_i\). Send this patch into its own copy of the unit sphere in \(\mathbb R^{q+1}\) via
\[
 w_i(z)=\big(z-c_i,\sqrt{1-|z-c_i|^2}\big).
\]
For \(z,z'\) in the same patch, their inner product \(t\) is nonnegative, and by (1)
\[
      t=1-\tfrac12|w_i(z)-w_i(z')|^2
             \ \le\ 1-d_H(F_z,F_{z'})/r .
\]
Write \(\Delta=d_H(F_z,F_{z'})\). Using the common inner ball,
\(F_{z'}\subset F_z+\Delta B^k\subset(1+\Delta/r)F_z\), so
\[
                         tF_{z'}\subset F_z .                          \tag{2}
\]
In the orthogonal direct sum of the spaces \(\mathbb R^k\otimes\mathbb R^{q+1}\) indexed by the finitely many patches, let \(C_*\) be the convex hull of all sets \(F_z\otimes w_i(z)\) embedded in their corresponding block. The ingredients form a compact union, so \(C_*\) is compact. It contains the origin and can be regarded as a body in its linear span. For \(z\in Z_i\), project it onto \(E_z=\mathbb R^k\otimes w_i(z)\), using the isometry \(x\mapsto x\otimes w_i(z)\) to identify \(E_z\) with \(\mathbb R^k\). The prescribed copy \(F_z\otimes w_i(z)\) projects onto \(F_z\). Every other set in the same block projects to \(tF_{z'}\), contained in \(F_z\) by (2), and sets in different blocks project to \(0\in F_z\). Orthogonal projection commutes with the convex hull. Thus the projection is exactly \(F_z\), proving \(3\Rightarrow1\). If the targets are symmetric, so is \(C_*\).

For a compact family of norm balls, pass to their polars, which again form a uniform round sandwich; polarity is bi-Lipschitz in Hausdorff distance on a fixed round sandwich by the support/radial reciprocal formula. The identity \((P_E C_*)^\circ_E=C_*^\circ\cap E\) yields all the original norm balls as central sections, hence gives the isometric embeddings. Conversely let \(T_F:(\mathbb R^k,\|\cdot\|_F)\to X\) be linear norm-isometric embeddings into a fixed finite-dimensional normed space. These need not be Euclidean isometries. In any fixed coordinates on \(X\), their Euclidean operator norms are uniformly bounded: \(\|u\|_F\le |u|/r\) and \(\|\cdot\|_X\) dominates a fixed positive multiple of Euclidean norm. Their adjoints satisfy \(T_F^*(B_{X^*})=F^\circ\). For the nontrivial inclusion, define the given unit dual functional of \(F\) on \(T_F(\mathbb R^k)\) via the isometry and extend it to \(X\) with the same norm by Hahn–Banach. The polars therefore lie in a bounded Lipschitz-parametrized family of linear images of one compact body. They have finite upper box dimension, as do the original norm balls. This criterion does not assume that the family is doubling.

## 3. The other A36 clause: unbounded hyperplane sections

For clarity, the following is a countable-truncation consequence of Klee, not a purported new compact dimension theorem. In \(\mathbb R^d\), all compact full-dimensional-in-their-plane hyperplane sections of a fixed closed convex \(K\), even after bounded or unbounded affine changes of coordinates inside their hyperplanes, form a family of Hausdorff dimension at most \(d^2\), when shapes are recorded in \(\mathbb R^{d-1}\). If \(K\) is unbounded, any compact section of \(K\) is exactly the same section of \(K\cap mB\) for a sufficiently large integer \(m\).

For each compact truncation, proper hyperplanes (those meeting the interior) have a \(d\)-dimensional chart parameter space. In chart-dependent isometric coordinates the sections vary locally Lipschitz in Hausdorff distance (Klee, §§2–3): use as basepoint a continuously varying point of the hyperplane in a fixed interior ball, and use small homotheties toward this point to absorb Hausdorff displacements caused by moving the plane. The affine changes of coordinates have \((d-1)^2+(d-1)\) parameters; taking a countable exhaustion of their parameter space and the chart domains shows that their joint image has Hausdorff dimension at most \(d+(d-1)^2+(d-1)=d^2\). Full-dimensional supporting sections are the facets, at most countably many by their positive, mutually essentially disjoint boundary area. Adding their affine images, and then taking the union over all truncations, does not increase the dimension bound. If a not necessarily closed \(K\) is allowed, its compact proper sections equal those of its closure (interpolate toward an interior point in the cutting plane), and a supporting full-dimensional section has a relative ball in some compact truncation. Its supporting hyperplane is therefore one of the facet hyperplanes of that closed truncation, a countable union of countable lists. For any one such hyperplane the nonclosed source has only one section, whether or not it coincides with the closure's. If the source itself has dimension at most \(d-1\), it has at most one full \((d-1)\)-dimensional section in its affine hull, so is no exception. When \(d=3\), the arbitrary-dimensional bump cubes from §1 give the negative answer to the unbounded-source question in A36. There is no contradiction with universal lower-dimensional **boundary** sections of bodies with greater codimension.

