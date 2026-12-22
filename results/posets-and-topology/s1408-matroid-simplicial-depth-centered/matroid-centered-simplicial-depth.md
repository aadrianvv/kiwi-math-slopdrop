# Matroid simplicial depth under cocircuit centering

Research candidate, 17 December 2026. Independent proof audit passed; final priority checking remains separate. This is an upper bound and equality criterion for a strong centering class, not a sharp formula for arbitrary realizations or arbitrary matroids.

Let \(M\) be a finite matroid of rank \(d+1\), \(d\ge1\), with independence complex \(\mathcal I\), dual \(M^*\), and \(|\mu(M^*)|\) the absolute Möbius invariant of the dual (zero in the presence of a loop of the dual). Assign \(v_e\in\mathbb R^d\) to each element. Assume
1. general position at the origin: no independent set of at most \(d\) elements has \(0\) in the convex hull of its assigned vectors;
2. cocircuit centering: \(0\in\operatorname{int}_{\mathbb R^d}\operatorname{conv}\{v_e:e\in C\}\) for every cocircuit \(C\) of \(M\).

Write \(\Delta=\{I\in\mathcal I:0\notin\operatorname{conv}\{v_e:e\in I\}\}\) and \(D=\#\{B:\ B\text{ is a basis and }0\in\operatorname{conv}\{v_e:e\in B\}\}\). For each \(u\in S^{d-1}\), let \(P_u=\{e:u\cdot v_e>0\}\). Then, over any field,
\[
 \widetilde H_i(\Delta)\cong\widetilde H_i(S^{d-1})\quad(0\le i\le d-1),
 \qquad
 D=1+|\mu(M^*)|-\widetilde\beta_d(\Delta).
 \tag{1}
\]
In particular \(D\le1+|\mu(M^*)|\), with equality if and only if every \(M|P_u\) has a coloop. More quantitatively, each hemisphere separately certifies
\[
  D\le 1+|\mu(M^*)|-|\mu((M|P_u)^*)|.
 \tag{2}
\]
Also every nonloop lies in some hitting basis, hence \(D\ge \lceil|E_{\rm nonloop}|/(d+1)\rceil\). For partition matroids with each color size ≥d+1, it is sharp by a small full-dimensional centering perturbation of the earlier colorful extremizers. The bound is not asserted sharp on a prescribed general matroid.

## 1. Spherical incidence

Cocircuit centering is equivalent to the following literal all-directions statement, including boundary directions: each \(P_u\) spans \(M\). Indeed a set spans exactly when it intersects every cocircuit, by the hyperplane-complement characterization. Each cocircuit intersects \(P_u\) for every \(u\) exactly when its support function is positive in every direction, equivalently \(0\) is in its full-dimensional interior.

On \(S^{d-1}\) let \(\mathcal P\) be the face poset of the arrangement of the nonzero \(v_e\)'s orthogonal hyperplanes. Centering ensures these normals span the ambient space, so the closed cones are pointed and the spherical cells give a regular cellulation of the sphere. Its order complex is the barycentric subdivision. Write \(P_\sigma=P_u\) for the constant positive set on the relative interior of a cell. In the face order \(\sigma\le\tau\), \(P_\sigma\subseteq P_\tau\).

Take the finite poset \(\mathcal Q\) of pairs \((\sigma,I)\) with \(I\ne\varnothing\) independent and \(I\subseteq P_\sigma\), ordered by \(\sigma\le\tau\), \(I\supseteq J\). Project to the opposite face poset of \(\Delta\). The lower fiber at \(I\) consists of all \((\sigma,J)\) with \(J\supseteq I\); the monotone map to \((\sigma,I)\) is pointwise above the identity and retracts the fiber onto the cell poset of
\[
 U_I=\{u\in S^{d-1}:u\cdot v_e>0\ \text{for every }e\in I\}.
\]
It is nonempty by strict separation and contractible by geodesic convexity inside one open hemisphere. The selected cell poset realizes a deformation retract of \(U_I\): it is the upward filter of cells contained in \(U_I\). On the barycentric subdivision of the whole sphere, a point of \(U_I\) has its largest supporting cell in the filter, so normalize the barycentric coefficients of filter vertices and set the others to zero. This gives a continuous deformation inside \(U_I\). Thus the first projection is a homotopy equivalence by the poset fiber lemma.

The lower fiber of the other projection, \(\mathcal Q\to\mathcal P\), at \(\sigma\) consists of \((\tau,I)\) with \(\tau\le\sigma\). The pointwise-increasing retraction \((\tau,I)\mapsto(\sigma,I)\) identifies its homotopy type with the independence complex of \(M|P_\sigma\) (opposite face order does not change realization). This matroid has rank \(d+1\); its independence complex has reduced homology only possibly in degree \(d\) by matroid shellability. Hence this projection induces homology isomorphisms through degree \(d-1\). One way to see the required homological poset fiber lemma is to form the non-Hausdorff mapping cylinder \(P\sqcup Q\), with \(p\le q\) iff \(f(p)\le q\), realizing a space homotopy equivalent to \(Q\) by the pointwise-increasing retraction onto \(Q\). Add the \(Q\)-vertices to the order complex of \(P\) in reverse linear extension. The link when adding \(q\) is the order complex of the lower fiber joined with the already-added strict upper ideal of \(q\); if the upper ideal is empty it is just the lower fiber. The lower fiber's reduced homology vanishes through \(d-1\), so the join's does too and the cone attachment has relative homology zero through degree \(d\). This proves the claimed isomorphisms. The same mapping cylinder argument with links contractible gives the homotopy version used above.

## 2. Depth and equality

Under general position, \(\Delta\) differs from \(\mathcal I\) only in the deletion of the \(D\) hitting \(d\)-simplices. The reduced Euler characteristic satisfies \(\widetilde\chi(\mathcal I)-\widetilde\chi(\Delta)=(-1)^d D\). A rank-\((d+1)\) matroid independence complex has top Betti number \(|\mu(M^*)|\) and all lower reduced homology zero. Substitute §1 in this Euler identity to obtain (1).

The independence complex on \(P_u\) is a \(d\)-dimensional subcomplex of \(\Delta\); its \(d\)-cycles inject into \(H_d(\Delta)\) because no \((d+1)\)-chains exist. Its top Betti number is \(|\mu((M|P_u)^*)|\), positive exactly when that dual is loopless, equivalently \(M|P_u\) is coloop-free. This proves (2) and necessity in the equality statement. Conversely if all restrictions \(M|P_\sigma\) have coloops, their complexes are cones. Then both projections of §1 are homotopy equivalences, \(\Delta\simeq S^{d-1}\), and \(\widetilde\beta_d(\Delta)=0\), as required.

## 3. Every nonloop participates

Fix a nonloop \(e\). Every cocircuit of the rank-\(d\) contraction \(M/e\) is a cocircuit of \(M\) not containing \(e\). Therefore the vectors of \(M/e\) with positive dot product against any nonzero direction span \(M/e\). Let \(y\) be a closest point to \(-v_e\) in the finite union of the polyhedral cones generated by independent subsets of \(M/e\). Represent \(y\) by a positive combination of a minimal support \(J\); its generating vectors are linearly independent (delete a coefficient via any linear dependence). If the residual \(w=-v_e-y\) is nonzero, \(w\) is orthogonal to every generator in \(J\) by infinitesimal two-sided perturbation of its positive coefficient. Thus \(|J|\le d-1\). The positive hemisphere for \(w\) spans \(M/e\), so it supplies \(i\) increasing the rank of \(J\). Then \(y+\varepsilon v_i\) is in the cone of an independent set and is closer for small \(\varepsilon>0\), a contradiction. Thus \(-v_e\) is in the cone of an independent set \(J\) of \(M/e\). By general position, \(J\cup\{e\}\) must contain \(d+1\) elements, so it is a hitting basis. Since hitting bases have size \(d+1\), the lower count follows.

## Scope and priority

[Loho–Sanyal, *Tropical Carathéodory with Matroids* (DCG 2023)](https://doi.org/10.1007/s00454-022-00446-0), §4.3 Question 4 asks for lower and upper bounds on matroid simplicial depth; Proposition 4.5 gives upper bound \(|\mu(M^*)|+\widetilde\beta_{d-1}(\Delta)\) leaving the latter term. Formula (1) evaluates this \((d-1)\)st Betti number exactly under explicit cocircuit centering, and (2) plus the coloop criterion describes the top-homology loss. Their preceding oriented-matroid Carathéodory theorem gives existence under a different/weaker condition; this note's elementary conical proof additionally covers each specified nonloop under stronger centering. The rank-\((d+1)\) partition-matroid case is the already sharp [Adiprasito–Brinkmann–Padrol–Paták–Patáková–Sanyal theorem](https://arxiv.org/abs/1607.00347), not new. The use of shellability/top Möbius invariant is standard matroid theory. A targeted search for the full matroid-centered formula, hemisphere-coloop equality test, or its appearance in work citing Question 4 located no exact prior; this is only an initial screen. No solution is claimed for realizations lacking cocircuit centering. 