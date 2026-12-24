# Voronoi’s conjecture for all unconditional parallelohedra
Research draft, 17 December 2026. **Exact scope:** all dimensions, assuming invariance under the individual coordinate reflections in some linear coordinate system. There is no assumption of coordinate permutation symmetry, being a zonotope, or a bound on code dimension. This does not resolve the unrestricted conjecture. Proof below is self-contained after the classical face-to-face lattice existence theorem. Independent proof audit passed; final priority checking remains separate.

## Statement
Let \(P\subset\mathbf R^d\) be a compact convex body with nonempty interior that tiles by translations and is invariant under every coordinate sign change. Then it is the Dirichlet–Voronoi cell of its centered face-to-face translation lattice for a **positive diagonal** quadratic form. In particular a diagonal linear change sends \(P\) to a Euclidean lattice Voronoi cell.

More precisely, normalize the shortest lattice vector on each positive coordinate axis to have length one. Then the lattice has the form
\[
 \Lambda=\mathbf Z^d+\tfrac12\mathcal C,
\]
where \(\mathcal C\le\mathbf F_2^d\) is a binary linear code without weight-one words, interpreted in this display by zero-one representatives. Every positive diagonal metric Voronoi cell of any such lattice is conversely an unconditional parallelohedron. The new direction is necessity, not the known construction of lattices from codes.

## 1. The lattice and its facet vectors
By the classical Venkov–McMullen theorem there is a face-to-face lattice tiling \(P+\Lambda\); it also guarantees \(P\) is a polytope. Center \(P\) at zero. If \(H\) is a facet with neighbor \(P+t\), the common facet is both \(H\) of \(P\) and \(t-H\) of \(P+t\), so its center is \(t/2\) and its neighbor vector is twice its center. The facet neighbor vectors generate \(\Lambda\): join interiors of any two tiles by a generic perturbed polygonal path meeting boundaries only in relative interiors of facets, and sum the steps. Coordinate reflections permute the facets and their centers. Thus they also preserve \(\Lambda\).

For each coordinate \(i\), choose \(v\in\Lambda\) with \(v_i\ne0\) (the lattice has full rank). Subtracting its \(i\)-th sign reflection shows that \(\Lambda\cap\mathbf Re_i\) is nonzero. Rescale positively in each coordinate so that its shortest positive vector is \(e_i\). Then \(e_i\in\Lambda\) and \(2v_i e_i\in\Lambda\) for every \(v\in\Lambda\), so \(2v_i\in\mathbf Z\). This gives \(\mathbf Z^d\subseteq\Lambda\subseteq\tfrac12\mathbf Z^d\) and the displayed binary-code representation. A weight-one word would put \(e_i/2\) in \(\Lambda\), impossible by normalization.

The body is downward closed in absolute coordinate values: independently contracting the magnitude of one coordinate is interpolation between a point and its reflection in that coordinate. In particular \(P\subseteq[-1/2,1/2]^d\). Otherwise \(P\) contains \(\alpha e_i\) with \(\alpha>1/2\), whence \(e_i/2\in\operatorname{int}P\) by convexity and \(0\in\operatorname{int}P\). Then \(e_i/2\) is in the interiors of both \(P\) and \(P+e_i\), contradiction. On the other hand
\[
 [-1/4,1/4]^d\subseteq P.
\]
Indeed \(x\) in this cube is in some \(P+\lambda\), and \(|x_i-\lambda_i|\ge |x_i|\) for every half-integer \(\lambda_i\). Downward closure applied to \(x-\lambda\in P\) gives \(x\in P\).

Let \(t\) be a facet neighbor vector. Its center \(t/2\) is in the relative interior of the shared facet, so \(P\) and \(P+t\) are the only tiles containing that point. Consequently for any **nonzero** \(v\in\Lambda\) with \(v/2\in P\) and \(v\equiv t\bmod 2\Lambda\), one has \(v=\pm t\): putting \(\lambda=(t-v)/2\in\Lambda\), the two distinct tiles with centers \(\lambda,\lambda+v\) also contain \(t/2\). The coordinate bounds on \(t/2\) give \(t_i\in\{-1,-1/2,0,1/2,1\}\). If a coordinate of \(t\) equals \(\pm1\), flipping it preserves the class modulo \(2\Lambda\) and keeps the half-vector in \(P\). Thus there can be no other nonzero coordinate, and \(t=\pm e_i\). Otherwise the nonempty support \(A\) of \(t\) is a codeword support. If \(A\) contained a proper nonempty codeword support, flipping that subset would also preserve the class: the difference is an integer vector whose mod-two class is that codeword, hence belongs to \(2\Lambda\). Again it could only produce \(\pm t\), contradiction. Hence \(A\) is a **circuit**, meaning an inclusion-minimal nonempty codeword support.

The normal of an axis facet is parallel to its axis (all other sign flips fix its center and facet). For a fractional neighbor it suffices to study the positive sign representative \(t_A=\tfrac12\mathbf1_A\); every sign variant is a facet if one is. The outward normal \(n_A\) vanishes outside \(A\), because the corresponding coordinate reflections preserve the facet. It is positive on \(A\): a negative entry would let the center \(t_A/2\) increase the supporting functional by a flip, and a zero entry on \(A\) would make its hyperplane (and therefore the facet) invariant under that flip while moving its unique center. Thus its supporting equation is \(n_A\cdot x=\frac14\sum_{i\in A}n_{A,i}\), with exactly positive support \(A\).

## 2. At the quarter-cube point every circuit is a wall
Let \(x_*=\tfrac14\mathbf1\). The tile centers incident at \(x_*\) are exactly \(\tfrac12 c\), \(c\in\mathcal C\). To see necessity, if \(x_*-\lambda\in P\subseteq[-1/2,1/2]^d\), half-integrality forces \(\lambda_i=0\) or \(1/2\). For sufficiency, \(x_*-\tfrac12 c\in[-1/4,1/4]^d\subseteq P\). Since the lattice tiling is locally finite, no other tiles occur in a sufficiently small neighborhood of \(x_*\).

Call \(g_A\) the sign flip on a support \(A\). Let \(F\) be the tangent cone of \(P\) at \(x_*\), translated to the origin. Its active facets are exactly the positive fractional facets: the axis bounds are strict there, and any negative entry of a fractional normal makes its bound strict. If \(\mathcal D\) is the family of supports that occur as fractional facets, then
\[
 F=\{u:n_A\cdot u\le0\text{ for every }A\in\mathcal D\}.
\]
The tangent cone of the tile with center \(\frac12 c\) is \(g_{\operatorname{supp}c}F\), since \(x_*-\frac12 c=g_{\operatorname{supp}c}x_*\) and \(P\) is invariant under that flip. These cones have disjoint interiors (and cover the space). Here the assertion about interiors also follows directly by taking a sufficiently small positive step from \(x_*\) in a cone-interior direction.

Suppose a circuit \(A\) were absent from \(\mathcal D\). Put \(u_i=0\) on \(A\) and \(u_i=-1\) off \(A\). Every \(B\in\mathcal D\) has an element outside \(A\) by circuit minimality, so every displayed inequality is strict at \(u\). Hence \(u\in\operatorname{int}F\), but \(g_Au=u\) also puts it in the interior of the tangent cone of the distinct tile with center \(t_A\), contradiction. Therefore \(\mathcal D\) comprises **all** circuits.

For each circuit \(A\), write \(K_A=\{u:n_A\cdot u=0\}\). The original tiles with centers \(0,t_A\) share their facet, and both are incident at \(x_*\) on it. Taking tangents to that shared facet gives
\[
 F\cap K_A=g_A F\cap K_A. \tag{1}
\]
Equivalently, on the shared facet hyperplane the two tiles coincide in a neighborhood of \(x_*\); active inequalities then determine exactly the displayed tangent sections.

## 3. Modular pairs have coherent normal ratios
For a coordinate set \(U\), let \(\mathcal C_U\) be the subcode of words supported in \(U\). Let \(A,B\) be distinct intersecting circuits such that \(\dim\mathcal C_{A\cup B}=2\). Put
\[
 U=A\cup B,\qquad E=A\triangle B,\qquad I=A\cap B,\quad L=A\setminus B,\quad R=B\setminus A.
\]
The last three regions are nonempty. The only nonzero subcode words have supports \(A,B,E\), and \(E\) is also a circuit since neither \(A\) nor \(B\) lies in \(E\). Consider the \(U\)-space cone \(F_U\) defined by just the three inequalities from these circuits.

To restrict (1) to the \(U\)-space, fix any \(u\in \mathbf R^U\) with \(n_A\cdot u=0\) and give all coordinates outside \(U\) the value \(-M\). Every circuit not contained in \(U\) has a strictly positive coefficient outside \(U\), so for sufficiently large \(M\) its inequality is strict both at this lift and its \(g_A\)-image. This only uses a finite list of inequalities for **these two chambers**; it does not assert anything about other chambers or a uniform \(M\) over all \(u\). Therefore
\[
 F_U\cap K_A=g_A F_U\cap K_A \quad\text{inside }\mathbf R^U. \tag{2}
\]
On \(K_A\) the restrictions of \(n_B,n_E\) are linearly independent. Indeed a dependence (both restrictions nonzero, as seen on \(R\)) would give \(n_B=\lambda n_E+\mu n_A\). On \(R\) this forces \(\lambda>0\), on \(I\) forces \(\mu>0\), and on \(L\) then yields a contradiction. Their two halfspaces in \(K_A\) hence specify exactly two distinct, irredundant facets. Equality (2) forces the two appropriately oriented restrictions of \(g_A n_B,g_A n_E\) to be positive multiples of those facet normals in some order. They cannot match \(n_B\) to \(g_A n_B\): such a match would give \(n_B=\lambda g_A n_B+\mu n_A\), with \(\lambda=1\) on \(R\), \(\mu=0\) on \(L\), and then a contradictory sign on \(I\). Consequently
\[
 n_B=\lambda g_A n_E+\mu n_A,\qquad \lambda>0,\quad\mu>0.
 \tag{3}
\]
Here positivity of \(\mu\) follows on \(I\). On \(I,L,R\) respectively, this says \(n_B=\mu n_A\), \(\lambda n_E=\mu n_A\), and \(\lambda n_E=n_B\). Thus the three circuit normals, after positive rescaling, are restrictions of one positive vector on \(U\). This is only a local conclusion for such intersecting modular pairs.

## 4. Binary basis pivots integrate all the local ratios
Choose a parity-check matrix \(H\) over \(\mathbf F_2\) with kernel \(\mathcal C\). A basis \(B_0\) is a set of independent columns spanning the column space. For each nonbasis element \(e\), its fundamental circuit \(D_e\) is the support of the unique codeword contained in \(B_0\cup\{e\}\) and containing \(e\); explicitly it is \(e\) plus the support of the column's expansion in \(B_0\). There are no zero columns since there are no singleton codewords. Two distinct fundamental circuits are a modular pair whenever they intersect: the union contains just two nonbasis elements, whose specified coefficients determine any codeword supported there, and the two words are independent. If they share a basis element \(b\), then after the pivot replacing \(b\) by \(e\), the fundamental circuit of another nonbasis \(f\) containing \(b\) changes to \(D_e\triangle D_f\). This is simply the unique representation after cancellation of the old \(b\); circuits avoiding \(b\) are unchanged, and the new nonbasis \(b\) has fundamental circuit \(D_e\).

Form the bipartite graph on basis and nonbasis elements, with edge \(e-b\) if \(b\in D_e\). Give it positive weight \(a(e,b)=n_{D_e,b}\). We show that for every basis and every simple cycle \((b_1,e_1,b_2,e_2,\ldots,b_\ell,e_\ell,b_1)\) the product of successive ratios
\[
 \prod_{j=1}^{\ell}\frac{a(e_j,b_{j+1})}{a(e_j,b_j)}=1,\qquad b_{\ell+1}=b_1, \tag{4}
\]
by induction on \(\ell\), simultaneously over all bases. For \(\ell=2\), this is exactly the proportionality on the intersection in (3). A chord splits a cycle into shorter cycles, with the weight on the chord canceling when their oriented products are multiplied. In the chordless case \(\ell\ge3\), pivot \(b_2\) with \(e_1\). Chordlessness ensures \(D_{e_1}\) contains \(b_1,b_2\) but not \(b_3\); \(D_{e_2}\) contains \(b_2,b_3\) but not \(b_1\); and the other circuits of the cycle avoid \(b_2\). Thus \(D_{e_2}'=D_{e_1}\triangle D_{e_2}\) contains \(b_1,b_3\), and all other required edges persist except the removed pair. The ratio from \(b_1\) to \(b_3\) via \(e_2\) in the new basis equals the product of the old two ratios via \(b_2\), by restricting (3) at \(b_1,b_2,b_3\). All entries used are strictly positive. The resulting shorter cycle in the new basis therefore has the same product, proving (4).

On each connected component the cycle condition defines positive potentials \(q_b\), unique up to scaling, by transporting ratios along paths between basis vertices. On an isolated basis vertex choose any positive value. For each nonbasis \(e\), there is then a scalar \(\rho_e>0\) such that \(a(e,b)=\rho_e q_b\) on every neighbor \(b\). Set \(q_e=n_{D_e,e}/\rho_e>0\). Now all fundamental circuit normals in this basis are proportional to \(q=(q_i)_{i=1}^d\) restricted to their supports.

Keep this single \(q\) while changing the basis. Every single exchange preserves the property: unchanged fundamental circuits and the pivot circuit require nothing; the other new circuits are modular symmetric differences described above, and (3) gives the same \(q\)-proportionality on them. Indeed rescale the two old normals to agree with \(q\) on the shared coordinates and use the explicit relations on \(L,R\). All bases are joined by exchanges: to approach a target basis, choose one of its columns not in the current basis and exchange it with a nontarget member of its fundamental circuit (some such member exists by independence of the target). Finally for any circuit \(D\) and \(e\in D\), extend \(D\setminus\{e\}\) to a basis. It cannot contain \(e\) since \(D\) is dependent, so \(D\) is then fundamental. Hence **every** \(n_A\) is a positive multiple of \(q|_A\).

## 5. Conclusion and literature
Let \(Q=\operatorname{diag}(q_i)\). Every outward facet normal is a positive multiple of \(Qt\) for its neighbor vector \(t\): this is automatic for axis vectors, proved for positive fractional vectors, and preserved by sign changes. The supporting hyperplane contains \(t/2\), so it is exactly the \(Q\)-metric bisector between \(0\) and \(t\). The lattice's true \(Q\)-Voronoi cell satisfies all those halfspaces and so is contained in \(P\). Both have volume \(\det\Lambda\) since both are lattice fundamental cells. A containment of full-dimensional compact convex sets of equal volume is equality. This proves the theorem, and \(Q^{1/2}\) provides the diagonal linear map. Conversely any such code lattice is sign-invariant (sign changes do not affect residues modulo \(\mathbf Z^d\)); positive diagonal \(Q\) preserves the reflections, so its lattice Voronoi cell is unconditional.

* Classical input: [McMullen, Convex bodies which tile space by translation (1980)](https://doi.org/10.1112/S0025579300010007), deriving existence of a face-to-face lattice tiling for a convex translational tile.
* General context and all dimensions through five: [A. Garber, Voronoi conjecture for five-dimensional parallelohedra (2025)](https://doi.org/10.1007/s00222-025-01325-0), [arXiv](https://arxiv.org/abs/1906.05193). This result is in the coordinatewise-symmetric subclass but with no dimension bound.
* Different all-dimensional classes: [Erdahl, Zonotopes, dicings, and Voronoi’s conjecture (1999)](https://doi.org/10.1006/eujc.1999.0294); [Ordine, 3-irreducible parallelotopes](https://arxiv.org/abs/1702.00510). Coordinate symmetry is not a zonotope assumption (the classical 24-cell is a coordinatewise-symmetric example with triangular two-faces).
* The facet vector criterion in Section 5 is also in [Deza–Grishukhin, Voronoi’s conjecture and space tiling zonotopes](https://doi.org/10.1112/S0025579300015461); the proof here derives exactly the necessary diagonal form. Construction A provides familiar examples; it does not alone give necessity for an arbitrary unconditional translational tile.
* Priority status: targeted searches for unconditional, coordinate-symmetric, coordinate-reflection, binary-code and Construction A formulations in English and Russian, including recent AI result indexes, have not located the same necessity theorem. Treat this as a provisional literature check, not a proof of absence.
