# Kuperberg’s four-dimensional circumscription question for cubic supports

Research draft, 17 December 2026. Independently checked. The full universal cover assertion is not proved.

**Theorem.** Let \(K\subset\mathbb R^4\) be a convex body of constant width \(1\) whose support function is of the form \(h_K(u)=1/2+T(u,u,u)\) on \(S^3\), where \(T\) is any real symmetric trilinear form. Then some rotated and translated regular cross-polytope of inradius \(1/2\) circumscribes \(K\), with every facet supporting it. The class includes arbitrary translations, since a linear function on the sphere is the restriction of a cubic \(u\mapsto |u|^2\ell(u)\). No symmetry beyond constant width is needed. More generally, for every cubic odd support term in an open dense set of the space of such cubics, *all* sufficiently small odd continuous perturbations of it still admit the required orientation and center (whenever they define support functions).

This is a scoped affirmative case of [Kuperberg (1999), end of §4, p. 98](https://nyjm.albany.edu/j/1999/5-6.pdf#page=8). Kuperberg explicitly reports the vanishing of the standard homological test for the 4D cross-polytope; that is not a disproof. [Lángi (2010), Theorem 1](https://arxiv.org/pdf/1007.2520#page=2) gives every centrally symmetric tangent 4-polytope with at most 14 facets, not this 16-facet polytope. [Chen, arXiv:2607.27227v2](https://arxiv.org/html/2607.27227v2) disproves the distinct 3D dodecahedral question, constructs other covers, and still lists the regular cross-polytope question. No precise antecedent for the cubic scope or the tensor lemma below was located in targeted searches, and no equivalent Kiwi main entry was found. The constant-width to odd-support reduction itself is already Kuperberg §1.

## 1. A repeated eigenvalue of an odd family

Let \(A_x\), for \(x\in S^3\), be a continuous family of self-adjoint endomorphisms on \(x^\perp\), with \(A_{-x}=-A_x\) under the literal identification of these hyperplanes. Some \(A_x\) has a repeated eigenvalue.

If not, the three ordered eigenspaces are continuous real line bundles on \(S^3\). All are trivial because \(S^3\) is simply connected (the two unit vectors in each line form a double cover). Thus choose continuous orthonormal eigenvectors \(v_1,v_2,v_3\), with the frame \((x,v_1,v_2,v_3)\) positively oriented, reversing one chosen field globally if necessary. At the antipode the end eigenvalues exchange order, so
\[
 v_1(-x)=\sigma_1v_3(x),\quad
 v_2(-x)=\sigma_2v_2(x),\quad
 v_3(-x)=\sigma_3v_1(x).
\]
The signs are constant by connectedness and \(\sigma_1\sigma_3=1\) upon applying the relations twice. In the frame determinant, the swap of the extreme eigenvectors and flip of \(x\) cancel, forcing \(\sigma_2=+1\). Therefore \(v_2:S^3\to S^3\) is even. It is homotopic to the identity by \(\cos(t)x+\sin(t)v_2(x)\), \(0\le t\le\pi/2\), because its field is unit tangent. But it factors through \(\mathbb{RP}^3\), and hence has even degree: the orientable double covering \(S^3\to\mathbb{RP}^3\) has degree two. This contradiction proves the claim.

## 2. Orthogonal cubic normal form and the cover

Given \(T\), take \(A_x\) on \(x^\perp\) defined by \(\langle A_xv,w\rangle=T(x,v,w)\). It satisfies the lemma. Put \(u_4=x\) at a repeated eigenvalue and choose an orthonormal eigenbasis \(u_1,u_2,u_3\) of \(x^\perp\). Then \(T(u_i,u_j,u_4)=0\) for distinct \(i,j\le3\). Rotate the two eigenvectors in one equal-eigenvalue plane through \(\pi/2\), keeping the remaining axis fixed. This preserves all three zero identities throughout the rotation, and at the endpoint negates \(T(u_1,u_2,u_3)\): the rotated pair becomes \(v,-u\) instead of \(u,v\). By continuity the remaining value vanishes somewhere along the rotation as well. Thus in the resulting basis
\[
 T(u_i,u_j,u_\ell)=0\qquad(i,j,\ell\text{ pairwise different}).
 \tag{1}
\]

The unit facet normals of the regular cross-polytope in this frame are \(n_\epsilon=\frac12\sum_{i=1}^4\epsilon_i u_i\) for the 16 sign choices. On these normals the expansion of \(T(n_\epsilon,n_\epsilon,n_\epsilon)\) contains only the degree-one sign characters and the four degree-three characters. The latter are zero by (1); terms with a repeated sign index reduce to degree one using \(\epsilon_i^2=1\). Hence there is one \(c\in\mathbb R^4\) with \(T(n_\epsilon,n_\epsilon,n_\epsilon)=\langle c,n_\epsilon\rangle\) for all \(\epsilon\). After translating by \(-c\), each supporting value is \(1/2\), as required. The inequalities bound \(\sum_i|\langle y,u_i\rangle|\le1\), precisely that regular cross-polytope, and every support plane touches the compact body.

## 3. Stable nonpolynomial scope

For an odd continuous \(f:S^3\to\mathbb R\) and an oriented orthonormal frame \(R\), let \(\Phi_f(R)\in\mathbb R^4\) consist of its degree-three Walsh coefficients on those 16 normals. Oddness excludes even characters, so \(\Phi_f(R)=0\) is precisely the common-center condition just used. The map \(f\mapsto\Phi_f\) is continuous from the sup norm to uniform maps on \(SO(4)\). For cubic \(f_T\), its coordinates are a fixed nonzero scalar times those in (1).

The smooth map \((T,R)\mapsto\Phi_{f_T}(R)\) is a submersion in \(T\) alone: for each fixed frame the four independent entries with three distinct indices can be prescribed freely. Therefore its zero set is a smooth manifold and, by Sard applied to its projection to the finite-dimensional tensor space, for a dense set of \(T\) the map \(\Phi_{f_T}:SO(4)\to\mathbb R^4\) has rank four at each zero. This property is open by compactness of \(SO(4)\) and continuity of the maps and derivatives. These regular fibers are nonempty by §2. At any regular zero restrict to a small four-dimensional coordinate disk transverse to the fiber; on its boundary the map avoids zero, and it has local degree \(\pm1\). Every sufficiently small continuous perturbation of \(\Phi_{f_T}\) therefore still has a zero on that disk, by homotopy invariance of degree. This proves the stated infinite-dimensional local extension without any smoothness assumption on the perturbation itself.

This does not extend to all odd functions by density: fixed-degree cubic supports are not dense in odd continuous functions. Nor does it assert nonzero characteristic class on the full frame quotient.
