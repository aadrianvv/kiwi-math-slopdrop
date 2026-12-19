# Projectively equivalent plane sections through an interior point force an ellipsoid

**Theorem.** Let \(K\subset\mathbb R^n\), \(n\ge3\), be a compact convex body with nonempty interior, and let \(p\in\operatorname{int}K\). Suppose every pair of sections of \(\partial K\) by two-dimensional affine planes through \(p\) are projectively equivalent, by projectivities between the projective completions of the planes. Then \(K\) is an ellipsoid. There is no strict convexity, boundary smoothness, symmetry, or requirement that the projectivities fix \(p\). Conversely, the sections of any ellipsoid through an interior point are ellipses and are even affinely equivalent.

This answers [Auerbach, Scottish Book Problem 84, printed p.164](https://amarketplaceofideas.com/wp-content/uploads/2024/06/the-scottish-cafe-book-mathematics-with-selected-problems-from-the-new-scottish-book-2ed.pdf#page=177), which asks exactly the projective question in \(\mathbb R^3\). [Klee and Grünbaum, Problem K16, printed pp.46–47](https://sites.math.washington.edu/~reu/papers/2010/mark/Unsolved_Problems_In_Intuitive_Geometry.pdf#page=50) attribute the question to Süss, but their cited [1926 paper](https://www.jstage.jst.go.jp/article/tmj1911/26/0/26_0_125/_pdf/-char/en) does not state it. The earliest exact formulation verified here is Auerbach’s 1935 entry; the problem also appears in [Soltan's survey, Problem 6.1 (2019)](https://doi.org/10.1007/s00010-018-0620-1), which dates Auerbach's formulation to 1935. The established Süss and Auerbach–Mazur–Ulam theorem assumes *affine* equivalence. The [1940 Auerbach paper](https://www.impan.pl/en/publishing-house/journals-and-series/studia-mathematica/all/9/1/93495/sur-une-propriete-caracteristique-de-l-ellipsoide) cited in some historical accounts states and proves a different theorem with transitivity of ambient projective automorphisms on the surface; the original §84 is still listed in the [unresolved/no-commentary appendix of the 2015 edition](https://amarketplaceofideas.com/wp-content/uploads/2024/06/the-scottish-cafe-book-mathematics-with-selected-problems-from-the-new-scottish-book-2ed.pdf#page=300). Thompson’s *Minkowski Geometry* (1996), Corollary 3.3.5, also concerns an ambient transitive action, by linear isometries, not projective equivalences between sections. We found no prior proof of the projective sections statement in the focused search.

The key is local continuous lifting for a family contained in a single projective orbit. Properness of the action on the space of convex bodies is not needed. A finite list of smooth moments cuts a slice meeting that orbit in a countable set, so a connected family cannot vary within the slice.

## 1. Local lifting in a projective orbit of convex bodies

Let \(G=\mathrm{PGL}_3(\mathbb R)\), acting on \(\mathbb{RP}^2\), and let \(D_0\) be a compact convex body in some affine chart. Fix a positive smooth density \(d\mu\) on \(\mathbb{RP}^2\). Write \(H_0=\{g\in G:gD_0=D_0\}\), a closed Lie subgroup. For a smooth real test \(\phi\), let
\[
  I_\phi(D)=\int_D\phi\,d\mu .
\]
For \(X\in\mathfrak g\), define \(T_X(\phi)=\left.\frac{d}{dt}\right|_{t=0} I_\phi(\exp(tX)D_0)\). This derivative exists and is linear in \(X\): changing variables to \(D_0\) differentiates only the smooth pullback density of the projective flow.

The common infinitesimal kernel of these moments is \(\mathfrak h_0=\operatorname{Lie}(H_0)\). One inclusion is automatic. For the other, let \(g_t=\exp(tX)\), and let \(J_{g_t}\) be the Jacobian for \(d\mu\). For all smooth \(\phi\), differentiation at arbitrary \(t\), using \(g_{t+s}=g_tg_s\), gives
\[
  \frac{d}{dt} I_\phi(g_tD_0)=T_X((\phi\circ g_t)J_{g_t}).
\]
If \(T_X\) vanishes on all tests, these integrals are constant. The indicators of \(g_tD_0\) and \(D_0\) agree almost everywhere. Each set is the closure of its interior, so equality almost everywhere with respect to the positive density implies equality of the sets (a point of either set outside the other would give an open interior patch outside the other). Thus \(g_t\in H_0\) for all \(t\), as claimed.

Choose a vector space complement \(\mathfrak m\) of \(\mathfrak h_0\) in \(\mathfrak g\), of dimension \(k\). The functionals \(X\mapsto T_X(\phi)\) span \(\mathfrak m^*\) under restriction, since their joint kernel there is zero. Choose \(k\) tests giving a basis, and let \(M=(I_{\phi_1},\dots,I_{\phi_k})\). The derivative in \(v\in\mathfrak m\), at \((v,D)=(0,D_0)\), of
\[
    \Psi(v,D)=M(\exp(v)D)
\]
is an isomorphism. The derivatives in \(v\) are continuous jointly with \(D\) in the Hausdorff topology of full-dimensional convex bodies in the chart. Indeed \(D_j\to D\) in this class implies \(1_{D_j}\to1_D\) in \(L^1(d\mu)\): every point off \(\partial D\) is eventually on the correct side, by Hausdorff convergence and separating hyperplanes, and \(\partial D\) has area zero. The change-of-variables integrands and their \(v\)-derivatives are smooth on the compact projective plane. Consequently, in a fixed small neighborhood \(V\) of \(D_0\), the derivative at \(v=0\) stays invertible for **every** \(D\in V\).

For every \(D\) sufficiently near \(D_0\) there is a continuous choice of small \(v(D)\) with \(v(D_0)=0\) and \(M(\exp(v(D))D)=M(D_0)\). To see this with a merely continuous parameter \(D\), put \(A=D_v\Psi(0,D_0)\) and apply the contraction theorem to
\[
       v\longmapsto v+A^{-1}\big(M(D_0)-\Psi(v,D)\big).
\]
On a sufficiently small fixed closed ball in \(\mathfrak m\) its derivative in \(v\) has norm less than \(1/2\), uniformly for \(D\) sufficiently near \(D_0\); its value at zero is small enough that the ball maps into itself. Uniform contraction and continuity of \(\Psi\) give continuity of the fixed point. Shrink the neighborhood of inputs further so that \(N(D)=\exp(v(D))D\) belongs to \(V\). All these small maps preserve the property of lying in the chosen affine chart, after taking \(V\) in a bounded chart neighborhood.

The orbit of \(D_0\) meets the slice
\[
      S=\{D\in V:M(D)=M(D_0)\}
\]
in at most countably many bodies. For a preimage \(g\) with \(gD_0\in S\), the smooth map \(a\mapsto M(aD_0)\) on \(G\) has rank \(k\) at \(g\): its differential along the \(k\) curves \(a=\exp(v)g\) is exactly the invertible \(D_v\Psi(0,gD_0)\). Near \(g\) its level set is an embedded manifold of dimension \(\dim G-k=\dim H_0\). The coset \(gH_0\) of the right action is an embedded manifold of that same dimension contained in the level set. Its inclusion into the level manifold is a local diffeomorphism at \(g\); in some ambient neighborhood of \(g\) the level set is therefore entirely in \(gH_0\). In particular the preimages of individual slice bodies form disjoint open sets in the subspace \(\{a\in G:aD_0\in S\}\). Second countability of that subspace implies that at most countably many are nonempty.

Now let \(D_x\) be a Hausdorff-continuous family of bodies all projectively equivalent to \(D_{x_0}=D_0\), with a locally connected parameter space. On a sufficiently small connected neighborhood of \(x_0\), the continuous map \(x\mapsto N(D_x)\) takes values in the countable subset \(S\cap G D_0\). A connected subset of a countable metric space is a singleton, as seen by taking distances from any one of its points. Thus \(N(D_x)=D_0\) throughout that neighborhood, and \(D_x=\exp(-v(D_x))D_0\). This gives the desired continuous projectivities. If the chosen fixed model is another body in the same orbit, precompose these local projectivities with a single projectivity from that model to \(D_0\).

## 2. A nonelliptic model cannot have a connected compact symmetry group

For a fixed planar convex body \(D\), set \(H=\operatorname{Aut}_{\rm proj}(D)\le G\). Suppose a nontrivial compact connected subgroup \(C\le H\) exists. Each element of \(G\) has a unique determinant-one representative because the matrices have odd size; this identifies \(G\) with \(\mathrm{SL}_3(\mathbb R)\). Lift \(D\) to its open cone of rays over the interior in a bounded affine chart. The lifts of elements of \(C\) preserve this cone, rather than interchange it with its negative, by connectedness and the identity element.

Average an interior cone vector over \(C\) to get a fixed interior vector \(x_*\); the convex hull of its compact orbit lies in the open cone. Similarly average a linear functional strictly positive on all nonzero vectors of the closed cone to get an invariant such functional \(\ell\). The original bounded affine chart supplies the initial positive functional. The slice \(\ell=1\) is a bounded affine realization of \(D\), and the fixed ray of \(x_*\) gives an interior point in it. The group now acts linearly about that point on the two-dimensional translation space \(\ker\ell\). Average an inner product there. The action is faithful (it also fixes \(x_*\)), so the connected compact image in \(\mathrm O(2)\) is nontrivial and is all of \(\mathrm{SO}(2)\). The invariant convex slice is a disk in this inner product. Thus \(D\) is projectively equivalent to a disk; since its original chart is bounded, its boundary is an ellipse.

It follows that, when \(D\) is not an ellipse, the identity component \(H^\circ\) has no nontrivial connected compact subgroup. By the [maximal compact subgroup theorem for connected Lie groups](https://doi.org/10.2307/1969548), a connected Lie group is homeomorphic to the product of a maximal compact subgroup and Euclidean space, with the maximal compact subgroup connected. Hence \(H^\circ\) is contractible in this case. This does **not** assert compactness or discreteness of \(H\).

## 3. The sphere of planes and the hairy-ball obstruction

It suffices first to work in \(\mathbb R^3\), with \(p=0\). Index the planes by their unit normals \(u\in S^2\), setting \(E_u=u^\perp=T_uS^2\) and \(D_u=K\cap E_u\). This family is Hausdorff-continuous in local orthonormal frames for \(E_u\): the radial function of \(K\) about \(0\) is continuous and restricts to the radial function in each of these planes. A projectivity taking \(\partial D_u\) to \(\partial D_v\) also takes the corresponding convex disks to one another. The inverse image of the target line at infinity misses \(\partial D_u\), so it cannot meet \(D_u\) at all (an affine line meeting the interior of a bounded convex disk meets its boundary). Thus the projectivity maps the whole disk into the target affine chart, where it is convex and is the convex hull of its image boundary.

Fix one model \(D=D_{u_0}\). Over each \(u\), take the set of projectivities \(T\) from the projective completion of the model plane to the projective completion of \(E_u\) with \(T(D)=D_u\). In local plane frames this has its natural subspace topology from \(G\). Composition on the right by \(H=\operatorname{Aut}_{\rm proj}(D)\) acts freely and transitively on each fiber. Section 1 gives continuous local sections, so this is a locally trivial principal \(H\)-bundle over \(S^2\).

If \(D\) is not an ellipse, this bundle is trivial: take a section on each closed hemisphere, available since each disk is contractible, and consider their transition loop on the equator. Its image is contained in one component of \(H\). Altering one trivialization by a constant makes the loop lie in \(H^\circ\). It then extends over a disk by Section 2; adjusting a hemisphere section by this extension joins the two sections. This uses no finiteness assumption on the component group.

Let \(T_u\) be the resulting global continuous family. Fix an interior point \(x\) of the model and a nonzero vector \(a\) in its affine tangent plane. The vector \(DT_u(x)a\) exists in \(E_u\), is nonzero, and varies continuously in \(u\): each \(T_u\) is a projective diffeomorphism defined in affine charts near \(x\) and \(T_u(x)\), and its derivative is continuous in the projectivity there. This would give a nowhere-zero tangent vector field on \(S^2\), a contradiction. Therefore \(D\), and hence every \(D_u\), is an ellipse.

## 4. Elliptic plane sections assemble to one ellipsoid

The theorem in dimensions \(n>3\) now reduces to the three-dimensional one by restriction to every three-dimensional affine subspace through \(p\): every two-plane section through \(p\) belongs to such a subspace, and the hypotheses persist there. Translate \(p\) to zero. Write \(r(u)>0\) for the radial value of \(K\) in direction \(u\). For unit \(u\) define
\[
     q(u)=\frac{1}{r(u)r(-u)},\qquad
     l(u)=\frac1{r(u)}-\frac1{r(-u)}.
\]
Extend \(q,l\) homogeneously with degrees \(2,1\), respectively, and by zero at the origin. On a plane through zero the elliptical disk has an equation \(Q(x)+L(x)\le 1\) with \(Q\) positive definite and \(L\) linear, normalized at zero. On every line its two intercepts are \(r(u)\) and \(-r(-u)\), so the coefficients of \(t^2,t\) in the normalized equation are exactly \(q(u),l(u)\). Thus \(q,l\) restrict to a quadratic form and a linear form on every two-plane.

Any two vectors lie in a two-plane, so \(l\) is additive and \(q\) satisfies the parallelogram identity everywhere. Their homogeneity and continuity imply that \(l\) is linear and \(q\) a quadratic form (equivalently polarize the parallelogram identity); its positivity on nonzero vectors is built into the formula. Finally \(q+l\le1\) has exactly the same two radial intercepts on every line as \(K\). It is therefore \(K\) itself, and completing the square gives an ellipsoid.
