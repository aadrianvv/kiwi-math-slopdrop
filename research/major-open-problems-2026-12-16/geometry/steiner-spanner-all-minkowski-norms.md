# Sharp uniform Steiner-spanner upper bound in every Minkowski norm

For a norm with unit ball \(K=-K\) on \(\mathbb R^d\), let \(W^K_\varepsilon(S)\) be the infimum of total \(K\)-length of a finite straight-segment Steiner network connecting every pair of terminals with stretch at most \(1+\varepsilon\), with Steiner points allowed anywhere. Put \(\alpha_d=(d^2-1)/(2d)\). Uniformly over **all norms**, all \(n=|S|\ge2\) and \(0<\varepsilon\le1\),
\[
 W^K_\varepsilon(S)\le C_d \operatorname{diam}_K(S)
       \min\{n^2,\ n^{1-1/d}\varepsilon^{-\alpha_d}\}.
\tag{1}
\]
No curvature, strict convexity, differentiability or fixed number of faces is required. This order is attained by average uniform input in a cube and by the worst \(n\)-point sets in a cube, and has the same sharp lattice analogue as the Euclidean result, for **each fixed norm having a nonempty \(C^2\) patch of positive definite second fundamental form** on its unit sphere. In particular all \(\ell_p\), \(1<p<\infty\), have matching orders. The lower constants may depend on the norm, the patch and coordinates. No matching lower is claimed for arbitrary polyhedral norms. The Euclidean theorem of the companion supplies sharp uniformity over the class of all norms. Here cube sidelength rather than norm diameter appears in the probabilistic and lattice statements, with norm-dependent constants.

This extends the Euclidean stretch–absolute-length package. [Tóth (2022), Conclusions, p. 25](https://arxiv.org/pdf/2206.14911#page=25) mentions Minkowski variants of his own non-Steiner estimates separately from the Steiner questions. We do not assert a solution of his non-Steiner norm generalization. Searches for arbitrary-Minkowski absolute-length Steiner spanners located lightness and sparsity results in Euclidean settings but no version of (1). The convex-geometric tool used below is the existing [Arya–da Fonseca–Mount width-based economical cap cover, SoCG 2016, Lemma 3.1](https://doi.org/10.4230/LIPIcs.SoCG.2016.11). The new use is dual: its summed region volume pays the reciprocal transverse lattice volumes, and convex extrapolation at the cap boundary pays the per-step directional rounding error.

## 1. Dual geometrical data and a robust family of directions

By a linear map and scalar normalization (John ellipsoid), assume \(P=K^\circ\) is in the canonical position of the cited cap-cover lemma; thus \(B_b\subset P\subset B_B\) for positive dimensional constants. Norm lengths and diameter are invariant under the simultaneous transform of point sets and balls, and Euclidean and \(K\)-length are comparable in this normalization. Use the Euclidean inner product to identify functionals with vectors. Apply the cap-cover lemma at a small width \(\delta>0\) to \(P\). It provides \(N=O_d(\delta^{-(d-1)/2})\) disjoint centrally symmetric regions \(R_i=\ell_i+M_i\), associated caps \(C_i\) of width \(\beta_d\delta\), and a constant \(\Lambda_d\) such that
\[
 R_i\subset C_i\subset \ell_i+\Lambda_d M_i,
 \qquad
 \text{for each width-\(\delta\) cap \(C\), some \(i\) has } R_i\subset C\subset C_i.
\tag{2}
\]
The support distances of \(P\) are bounded above and below; in particular \(|\ell_i|\) is bounded above and away from zero for small \(\delta\).

Let \(H_i=\ker \ell_i\) and
\[
 A_i=\{z\in H_i: |m\cdot z|\le\delta\ \forall m\in M_i\}
       =\delta\big(\operatorname{proj}_{H_i}M_i\big)^\circ
\]
with the polar taken within \(H_i\). Each \(M_i\) contains a centered Euclidean ball of radius \(c_d\delta\): the cap \(C_i\) contains a ball of order \(\delta\), obtained as a convex combination of an apex with a sufficiently small multiple of the fixed inner ball of \(P\). Transfer this ball using \(C_i\subset\ell_i+\Lambda_d M_i\); symmetry and convexity recenter it. Hence \(A_i\subset B_{C_d}\). For a centrally symmetric body that contains \(B_{c_d\delta}\), fibers above half its orthogonal projection have length at least \(c_d\delta\): interpolate a point in each original fiber with the centered diameter segment perpendicular to the projection. Thus
\(\operatorname{vol}_{d-1}(\operatorname{proj}_{H_i}M_i)\le C_d\delta^{-1}\operatorname{vol}_d(M_i)\). John ellipsoid comparison in \(H_i\) gives the elementary lower bound on each polar volume product. All \(R_i\) lie in \(P\setminus(1-C_d\delta)P\), whose volume is \(O_d(\delta)\): a width-\(\beta_d\delta\) cap cannot meet a sufficiently contracted copy because its support distance is bounded below. Disjointness and the volume product bound give
\[
       \sum_i \operatorname{vol}_{d-1}(A_i)^{-1}\le C_d\delta^{-(d-1)}.
\tag{3}
\]

Given any \(K\)-unit direction \(u\), its corresponding polar cap is \(C(u)=\{q\in P:q\cdot u\ge1-\delta |u|\}\), of Euclidean width \(\delta\). Choose \(i\) as in (2) for this cap; we say this direction uses \(i\) below. Put \(a=u/\ell_i(u)\), so \(\ell_i(a)=1\) and \(1-C_d\delta\le\ell_i(u)\le1\). Let \(v_i\in\partial K\) be the outward direction defining the support plane of \(C_i\), scaled to \(K\)-norm one, and put \(U_i=v_i/\ell_i(v_i)\). Again the denominator is \(1-O_d(\delta)\), since \(R_i\subset C_i\). The transverse coordinate map \(\pi_i(x)=x-\ell_i(x)U_i\) maps into \(H_i\) and has bounded Euclidean operator norm. Since \(\ell_i\pm m\in R_i\) for \(m\in M_i\), the constraints of \(C(u)\) give \(|m\cdot u|\le\delta|u|\); the analogous constraint in \(C_i\) gives \(|m\cdot v_i|\le \beta_d\delta|v_i|\). Thus
\[
                     a-U_i\in C_d A_i .
\tag{4}
\]

There is a dimensional \(c_d>0\), independent of \(i,\delta,u\), such that
\[
           \|a+z\|_K\le 1+C_d\delta\qquad(z\in c_d A_i).
\tag{5}
\]
For \(q\in C(u)\subset\ell_i+\Lambda_d M_i\), \(|q\cdot z|\le\Lambda_d c_d\delta\), since \(z\perp\ell_i\). For \(q\in P\setminus C(u)\), take \(q_0\in P\) satisfying \(q_0\cdot u=1\) and the point \(q'=(1-s)q_0+s q\) at the cap boundary, with \(s=\delta |u|/(1-q\cdot u)\). Both \(q_0,q'\) are in the cap, so
\[
 q\cdot z\le\Lambda_d c_d\delta+
        \frac{2\Lambda_d c_d}{|u|}(1-q\cdot u).
\]
The coefficient of the deficit can be made at most one since \(|u|\) is bounded below. As \(q\cdot a=(1-(1-q\cdot u))/\ell_i(u)\) and \(\ell_i(u)\le1\), it pays this deficit. Thus \(q\cdot(a+z)\le 1/\ell_i(u)+\Lambda_d c_d\delta\) for every \(q\in P\). Taking the supremum proves (5). Notice that a symmetric transverse enlargement is needed only for the rounding perturbation, not for the whole direction family.

## 2. Finite portal networks and the multiscale upper bound

Choose \(\delta=c'_d\varepsilon\) small enough for (5) and the cover. In direction family \(i\), use coordinates \(t=\ell_i(x)\), \(w=\pi_i(x)\), with inverse \(x=tU_i+w\). At scale \(r\), the longitudinal grid spacing is \(h=r/16\). In \(H_i\) choose the principal axes of a John ellipsoid of \(A_i\), with semiaxes \(a_{i1},\ldots,a_{i,d-1}\). The transverse grid spacings are \(h\eta_d a_{ij}\), where \(\eta_d>0\) is sufficiently small depending only on dimension. Orthogonal coordinate rounding then errs by a vector in \((c_d/4)h A_i\). A grid edge increases \(t\) by \(h\) and changes each transverse lattice index by an integer of absolute value at most \(J_d\), a fixed constant chosen below. Such edges have length \(O_d(h)\), since \(A_i\) and \(U_i\) are bounded. Each terminal \(x\) is attached to all nearby transverse grid points with \(w-\pi_i(x)\in B_d h A_i\) in its two layers of indices \(\lfloor t_x/h\rfloor+2\), \(\lceil t_x/h\rceil-2\). Take \(B_d\) sufficiently large; the number of attachments is \(O_d(1)\) using the comparison of \(A_i\) to its ellipsoid and their lengths are \(O_d(h)\). The letters \(B_d,J_d\) denote only dimensional constants.

For a pair \(x,y\) with \(K\)-length \(l\ge r\), take \(u=(y-x)/l\) and the corresponding \(i\). Its \(t\)-separation is \(\ell_i(u)l\ge l/2\) and therefore the forward layer from \(x\) precedes the backward layer from \(y\) (their advances from either endpoint are at most \(2h\)). At every intervening grid layer round the transverse position of the actual straight segment \(xy\), using the specified axes. For the two portal layers this differs from the respective endpoint’s \(w\) by at most \(2h(a-U_i)\) in absolute \(A_i\)-gauge plus the rounding error. By (4) the required portals are among the attached points when \(B_d\) is chosen large. Consecutive rounded transverse displacements are \(h(a-U_i)\) plus two rounding errors, so they are allowed by taking \(J_d\) large compared with the fixed dimensional gauge bound and inverse mesh factor. For each connection, including either endpoint attachment, its displacement divided by its positive longitudinal displacement is \(a+z\) with \(z\in c_d A_i\): the error is at most two rounding errors, and the longitudinal displacement is at least \(h\). By (5), the route length is at most
\[
 (1+C_d\delta)\,\ell_i(y-x)\le(1+\varepsilon)\|y-x\|_K.
\]
For the first inequality one adds the positive longitudinal displacements, exactly telescoping. No segment of the actual route is required to follow the center direction \(U_i\).

For terminals in a Euclidean cube of side \(H\), restrict the \(i\)-grid to their containing box in \((t,w)\) coordinates, padded by \(O_d(h)\) per coordinate; all actual segments and rounded endpoints are inside since the coordinate maps are bounded, the reference straight segments are in the box, and \(A_i\) is bounded. If \(H\ge r\), the vertex count is at most
\[
 C_d (H/r)^d \prod_j a_{ij}^{-1}
 \asymp_d (H/r)^d\,\operatorname{vol}_{d-1}(A_i)^{-1},
\]
using \(a_{ij}=O_d(1)\) to absorb the usual \(1+\) in each interval count. Each vertex has \(O_d(1)\) incident edges of length \(O_d(r)\). Summing by (3) gives grid cost at most \(C_d H^d \delta^{-(d-1)}r^{1-d}\), and in a cube of side \(O_d(r)\) this is \(C_d r \delta^{-(d-1)}\). Attachment cost for \(m\) terminals is \(C_d m r \delta^{-(d-1)/2}\). These are exactly the two Euclidean-grid bounds with \(\theta=\sqrt\delta\). As terminal separations in \(K\)-norm and Euclidean length are comparable in this normalization, at a short scale the enlargement factor of spatial cubes needs only a dimensional constant.

For completeness, rescale the containing cube to side \(n^{1/d}\) and put \(R=\delta^{-(d-1)/(2d)}\). When \(R\le n^{1/d}\), the large-distance grid at \(R\) costs at most
\[
 C_d n\big(\delta^{-(d-1)} R^{1-d}+\delta^{-(d-1)/2}R\big)
       =C'_d n\delta^{-\alpha_d}.
\]
At each dyadic scale \(r<R\), use spatial \(r\)-cubes with bounded enlargements. In an enlarged cube with at most \(\delta^{-(d-1)/2}\) terminals insert all pair segments; otherwise use the local grid. The cost in either case is at most \(C_d m r\delta^{-(d-1)/2}\). Bounded multiplicity of cube enlargements and summation in \(r\) give the same total order; there are finitely many necessary scales. If \(R>n^{1/d}\), the complete graph is already within this order, since \(n^{1+1/d}\le R^{d+1}\). The complete graph can also always be used to give the smaller regime in (1). Undoing the rescaling and the John normalization, the side of a Euclidean cube containing the transformed point set is \(O_d(\operatorname{diam}_K(S))\), which gives (1) in the stated invariant form.

## 3. Matching lower when one strictly curved patch exists

Take a compact smaller patch \(V\) with nonempty relative interior contained in the \(C^2\) positive-curvature patch of the unit sphere of the fixed norm. For \(u\in V\) let \(\lambda_u\) be its supporting functional, normalized so \(\lambda_u(u)=1\). There is a constant \(c>0\) such that
\[
 1-\lambda_u(v)\ge c\|u-v\|_K^2\qquad (u\in V,\ v\in\partial K).
\tag{6}
\]
This follows by the uniform positive quadratic second-order bound in local tangent coordinates near \(u\); away from \(u\) use compactness and the fact that the support hyperplane touches only \(u\). Any other contact would force a flat segment in the local patch. Constants may depend on the norm and patch.

In the lower-bound argument restrict all admitted pair directions to \(V\). For a path from \(x\) to \(y=x+lu\) satisfying stretch \(1+\varepsilon\), write the nonnegative directional defects of its \(K\)-unit segments as \(1-\lambda_u(v)\); multiplied by segment lengths, they sum exactly to the excess over \(l\). By (6), discarding segments with direction farther than \(C\sqrt\varepsilon\) from \(u\) loses at most \(l/8\) if \(C\) is large. Projection by \(\lambda_u\) gives at least \(l/2\) length in the middle axial interval before discarding, exactly as for the Euclidean tubes. Also every point \(z\) of the path satisfies \(\|z-x\|_K+\|y-z\|_K\le(1+\varepsilon)l\), so the individual nonnegative defects of its two displacements sum to at most \(\varepsilon l\). By (6) this bounds the Euclidean distance of \(z\) to the axis \(xy\) by \(C l\sqrt\varepsilon\), since each displacement length is at most \(2l\) and Euclidean and norm length are comparable. Thus the good middle pieces for two routes can meet in positive length only if both endpoints of the second pair are in a cylinder around the first pair’s axis of axial length \(O(r)\) and radius \(O(r\sqrt\varepsilon)\), for pair lengths \(O(r)\). To see this, any common subsegment gives aligned axes up to \(O(\sqrt\varepsilon)\) after reversal, and both routes are in their stated tubes with points \(O(r)\) from the endpoints. These are the same two cylinder properties needed by the Euclidean lower-bound counts.

As in the Euclidean companion, the random optimum is measurable by taking the infimum over countably many finite graph types, also restricting Steiner vertices to successively larger compact cubes and taking the infimum over those cubes; for a fixed type and cube the projected sublevel sets are compact. Here no statement that projection onto the original cube is contractive is needed.

For uniform input the allowed directions occupy a fixed open sector, so the probability of the Euclidean shell of radius \(r\) in this sector is still \(\Omega((r/L)^d)\) from a central start. Its cylinder has volume \(O(r^d\varepsilon^{(d-1)/2})\). At \(r=\kappa L\min\{1,n^{-1/d}\varepsilon^{-(d-1)/(2d)}\}\), with small norm-dependent \(\kappa\), the probability that no other terminal lies in the cylinder is bounded below and each such pair charges disjoint length at least \(c r\). This gives the matching order of (1) in the cube.

For the integer lattice, choose a small rectangular box of direction vectors (before scaling) whose rays have \(K\)-unit directions in \(V\) and whose first coordinate is bounded above and below by positive constants after a coordinate permutation and reflection. At scale \(r\), this box contains \(\Omega(r^d)\) primitive integer vectors: the number divisible by any \(k\ge2\) is at most its leading volume term times \(\sum_{k\ge2} k^{-d}<1\), plus \(O(r^{d-1}\log(2r))\) from expanding the products of the coordinate counts. A noncollinear lattice point in the cylinder gives determinants \(v_1w_j-w_1v_j\) of magnitude at most \(D=Cr^2\sqrt\varepsilon\), all divisible by \(g=\gcd(v_1,w_1)\) and not all zero. Hence \(g\le D\). For fixed \(v_1,w_1\) there are \(O((D/g)^{d-1})\) determinant tuples and \(O(g^{d-1})\) choices of the remaining \(v_j\) by residue classes, with the \(w_j\) determined. Over the \(O(r^2)\) first-coordinate choices this spoils at most \(Cr^{2d}\varepsilon^{(d-1)/2}\) directions. At \(r=\lfloor\kappa\min\{M,\varepsilon^{-(d-1)/(2d)}\}\rfloor\) this is a small fraction for small \(\kappa\). Each remaining primitive direction can be used from \(\Omega(M^d)\) starting sites. Distinct counted intervals on the same line have disjoint middles because they are consecutive primitive lattice steps; different lines cannot share good length by the cylinder condition. Thus total forced length is \(\Omega(M^d r^{d+1})\). If \(r\) is bounded, disjoint small Euclidean balls about all lattice terminals give \(\Omega(M^d)\) by norm equivalence. This proves the claimed matching lattice order \(M^d\min\{M^{d+1},\varepsilon^{-\alpha_d}\}\).
